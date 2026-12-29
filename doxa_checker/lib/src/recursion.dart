/// Independent verification of the structural recursion guard.
///
/// This implements CORE 8.4 without importing the kernel: guarded
/// definitions (those with core recursion metadata) are checked against the
/// strict-subterm rule, and non-recursive definitions may not refer to
/// themselves. Encoded well-founded recursion has null core metadata and is
/// checked by ordinary typing and conversion.
library;

import 'diagnostic.dart';
import 'env.dart';
import 'term.dart';
import 'value.dart';

/// Verifies every definition's recursion contract in [globals].
///
/// Guarded groups are verified member by member. A cross-member call that
/// passes the caller's designated parameter unchanged is recorded as an
/// unguarded edge; those edges must be acyclic. Every other call must pass
/// a strict subterm of the caller's designated parameter. Each member's
/// `verified` flag is set only after its whole group passes.
void verifyRecursion(Globals globals) {
  for (final def in globals.defs.values) {
    if (!def.recursive) {
      _rejectNonRecursiveSelfReference(def);
    }
  }
  for (final group in globals.groups.values) {
    _verifyGroup(globals, group);
  }
}

Never _fail(String declaration, String message, {Term? left, Term? right}) {
  throw CheckerError(
    'RecursionUnverified',
    'CORE 8.4',
    message,
    declaration: declaration,
    left: left,
    right: right,
  );
}

void _rejectNonRecursiveSelfReference(TopDef def) {
  final bare = def.id.substring(def.id.lastIndexOf('/') + 1);
  void walk(Term term) {
    switch (term) {
      case TTop(:final name):
        if (name == def.id || name == bare) {
          _fail(
            def.id,
            'definition "${def.id}" has null recursion metadata but its '
            'body references itself',
            left: term,
          );
        }
      case TApp(:final fn, :final arg):
        walk(fn);
        walk(arg);
      case TLam(:final domain, :final body):
        walk(domain);
        walk(body);
      case TPi(:final domain, :final codomain):
        walk(domain);
        walk(codomain);
      case TData(:final args):
        for (final arg in args) {
          walk(arg);
        }
      case TConstr(:final args):
        for (final arg in args) {
          walk(arg);
        }
      case TRec(:final motiveSort):
        if (motiveSort != null) walk(motiveSort);
      case TMutualRec(:final motiveSorts):
        for (final sort in motiveSorts) {
          if (sort != null) walk(sort);
        }
      case TMatch(:final scrutinee, :final motive, :final cases):
        walk(scrutinee);
        if (motive != null) walk(motive);
        for (final arm in cases) {
          walk(arm.body);
        }
      case TProj(:final expr):
        walk(expr);
      case TQuot(:final carrier, :final relation, :final sort):
        walk(carrier);
        walk(relation);
        walk(sort);
      case TQuotMk(:final arg, :final sort):
        walk(arg);
        walk(sort);
      case TQuotLift(:final fn, :final proof):
        walk(fn);
        walk(proof);
      case TQuotSound(:final lhs, :final rhs, :final proof):
        walk(lhs);
        walk(rhs);
        walk(proof);
      case TQuotInd(:final motive, :final proof):
        walk(motive);
        walk(proof);
      case TType() || TProp() || TSProp() || TBound():
        return;
    }
  }

  walk(def.body);
}

void _verifyGroup(Globals globals, Group group) {
  final members = <TopDef>[];
  final byBare = <String, TopDef>{};
  for (final name in group.members) {
    final def = globals.defsByBareName[name];
    if (def == null) {
      _fail(
        group.id,
        'group "${group.id}" names "$name", which is not a definition',
      );
    }
    members.add(def);
    byBare[name] = def;
  }
  final edges = <_CrossEdge>[];
  for (final caller in members) {
    final verifier = _GuardVerifier(globals, byBare, caller, edges);
    verifier.verify();
  }
  _rejectCrossCallCycle(group, members, edges);
  for (final def in members) {
    def.verified = true;
  }
}

final class _CrossEdge {
  final TopDef caller;
  final TopDef callee;

  const _CrossEdge(this.caller, this.callee);
}

void _rejectCrossCallCycle(
  Group group,
  List<TopDef> members,
  List<_CrossEdge> edges,
) {
  if (edges.isEmpty) return;
  final adjacency = <String, List<_CrossEdge>>{};
  for (final edge in edges) {
    (adjacency[edge.caller.id] ??= <_CrossEdge>[]).add(edge);
  }
  final white = <String>{for (final member in members) member.id};
  final grey = <String>{};
  void visit(String node) {
    white.remove(node);
    grey.add(node);
    for (final edge in adjacency[node] ?? const <_CrossEdge>[]) {
      if (grey.contains(edge.callee.id)) {
        _fail(
          edge.caller.id,
          'unguarded cross-call cycle in group "${group.id}": '
          '"${edge.caller.id}" calls "${edge.callee.id}" with the '
          'designated parameter unchanged',
        );
      }
      if (white.contains(edge.callee.id)) {
        visit(edge.callee.id);
      }
    }
    grey.remove(node);
  }

  for (final member in members) {
    if (white.contains(member.id)) visit(member.id);
  }
}

final class _GuardVerifier {
  final Globals globals;
  final Map<String, TopDef> byBare;
  final Map<String, TopDef> byId;
  final TopDef caller;
  final List<_CrossEdge> edges;

  _GuardVerifier(this.globals, this.byBare, this.caller, this.edges)
    : byId = {for (final def in byBare.values) def.id: def};

  int get designatedLevel {
    final value = caller.decreasingArg;
    if (value == null) {
      _fail(
        caller.id,
        'definition "${caller.id}" has no designated decreasing argument',
      );
    }
    return value;
  }

  void verify() {
    final arity = caller.arity;
    final designated = caller.decreasingArg;
    if (arity == null || arity <= 0) {
      _fail(caller.id, 'definition "${caller.id}" has no positive arity');
    }
    if (designated == null || designated < 0 || designated >= arity) {
      _fail(
        caller.id,
        'definition "${caller.id}" has decreasingArg $designated outside '
        '0..${arity - 1}',
      );
    }
    _walk(caller.body, 0, const <int>{});
    _walk(caller.type, 0, const <int>{});
  }

  TopDef? _memberFor(String name) => byId[name] ?? byBare[name];

  bool _isGroupMember(String name) => _memberFor(name) != null;

  int? _boundLevel(Term term, int depth) {
    if (term is! TBound) return null;
    return depth - 1 - term.index;
  }

  bool _isSubtermSource(Term term, int depth, Set<int> strict) {
    final level = _boundLevel(term, depth);
    if (level == null) return false;
    return level == designatedLevel || strict.contains(level);
  }

  (Term, List<Term>) _flattenApp(Term term) {
    final args = <Term>[];
    var current = term;
    while (current is TApp) {
      args.add(current.arg);
      current = current.fn;
    }
    return (current, args.reversed.toList());
  }

  void _walk(Term term, int depth, Set<int> strict) {
    switch (term) {
      case TType() || TProp() || TSProp() || TBound():
        return;
      case TTop(:final name):
        if (_isGroupMember(name)) {
          _fail(
            caller.id,
            'reference to group member "$name" is not a fully applied call',
            left: term,
          );
        }
        return;
      case TApp():
        _walkApp(term, depth, strict);
        return;
      case TLam(:final domain, :final body):
        _walk(domain, depth, strict);
        _walk(body, depth + 1, strict);
        return;
      case TPi(:final domain, :final codomain):
        _walk(domain, depth, strict);
        _walk(codomain, depth + 1, strict);
        return;
      case TData(:final args):
        for (final arg in args) {
          _walk(arg, depth, strict);
        }
        return;
      case TConstr(:final args):
        for (final arg in args) {
          _walk(arg, depth, strict);
        }
        return;
      case TRec(:final motiveSort):
        if (motiveSort != null) _walk(motiveSort, depth, strict);
        return;
      case TMutualRec(:final motiveSorts):
        for (final sort in motiveSorts) {
          if (sort != null) _walk(sort, depth, strict);
        }
        return;
      case TMatch(:final scrutinee, :final motive, :final cases):
        _walk(scrutinee, depth, strict);
        if (motive != null) _walk(motive, depth, strict);
        final source = _isSubtermSource(scrutinee, depth, strict);
        for (final arm in cases) {
          if (arm.ctorName == null) {
            _walk(arm.body, depth, strict);
            continue;
          }
          final extended =
              source
                  ? {
                    ...strict,
                    for (var i = 0; i < arm.nBinders; i++) depth + i,
                  }
                  : strict;
          _walk(arm.body, depth + arm.nBinders, extended);
        }
        return;
      case TProj(:final expr):
        _walk(expr, depth, strict);
        return;
      case TQuot(:final carrier, :final relation, :final sort):
        _walk(carrier, depth, strict);
        _walk(relation, depth, strict);
        _walk(sort, depth, strict);
        return;
      case TQuotMk(:final arg, :final sort):
        _walk(arg, depth, strict);
        _walk(sort, depth, strict);
        return;
      case TQuotLift(:final fn, :final proof):
        _walk(fn, depth, strict);
        _walk(proof, depth, strict);
        return;
      case TQuotSound(:final lhs, :final rhs, :final proof):
        _walk(lhs, depth, strict);
        _walk(rhs, depth, strict);
        _walk(proof, depth, strict);
        return;
      case TQuotInd(:final motive, :final proof):
        _walk(motive, depth, strict);
        _walk(proof, depth, strict);
        return;
    }
  }

  void _walkApp(Term term, int depth, Set<int> strict) {
    final (head, args) = _flattenApp(term);
    if (head is TTop && _isGroupMember(head.name)) {
      _checkCall(head.name, args, depth, strict, head);
      for (final arg in args) {
        _walk(arg, depth, strict);
      }
      return;
    }
    if (head is TRec) {
      _walkRecursorApp(head, args, depth, strict);
      return;
    }
    if (head is TMutualRec) {
      _walkMutualRecursorApp(head, args, depth, strict);
      return;
    }
    _walk(head, depth, strict);
    for (final arg in args) {
      _walk(arg, depth, strict);
    }
  }

  void _checkCall(
    String calleeName,
    List<Term> args,
    int depth,
    Set<int> strict,
    Term head,
  ) {
    final callee = _memberFor(calleeName);
    if (callee == null) {
      _fail(
        caller.id,
        'call head "$calleeName" is not a member of group "${caller.group}"',
        left: head,
      );
    }
    final arity = callee.arity;
    if (arity == null || arity <= 0) {
      _fail(
        caller.id,
        'group member "${callee.id}" has no positive arity',
        left: head,
      );
    }
    if (args.length != arity) {
      _fail(
        caller.id,
        'call to "${callee.id}" is ${args.length < arity ? 'under-applied' : 'over-applied'}: '
        '${args.length} argument(s), arity $arity',
        left: head,
      );
    }
    final decreasing = callee.decreasingArg;
    if (decreasing == null || decreasing < 0 || decreasing >= arity) {
      _fail(
        caller.id,
        'group member "${callee.id}" has decreasingArg $decreasing outside '
        '0..${arity - 1}',
        left: head,
      );
    }
    final designatedArg = args[decreasing];
    final level = _boundLevel(designatedArg, depth);
    final guarded = level != null && strict.contains(level);
    if (guarded) return;
    final unchanged = level != null && level == designatedLevel;
    if (callee.id == caller.id) {
      _fail(
        caller.id,
        'self-call to "${callee.id}" is not guarded: argument '
        '${decreasing + 1} is not a strict subterm of the designated '
        'parameter',
        left: designatedArg,
      );
    }
    if (unchanged) {
      edges.add(_CrossEdge(caller, callee));
      return;
    }
    _fail(
      caller.id,
      'call to "${callee.id}" is not guarded: argument '
      '${decreasing + 1} is not a strict subterm of the designated '
      'parameter and does not pass it unchanged',
      left: designatedArg,
    );
  }

  void _walkRecursorApp(
    TRec recursor,
    List<Term> args,
    int depth,
    Set<int> strict,
  ) {
    final data = globals.data[recursor.dataName];
    if (data == null) {
      _fail(
        caller.id,
        'recursor names unknown inductive "${recursor.dataName}"',
        left: recursor,
      );
    }
    if (recursor.motiveSort != null) {
      _walk(recursor.motiveSort!, depth, strict);
    }
    final paramCount = data.paramCount;
    final motiveIndex = paramCount;
    final indexStart = motiveIndex + 1;
    final methodStart = indexStart + data.indexCount;
    final scrutineeIndex = methodStart + recursor.branches.length;
    final required = scrutineeIndex + 1;
    if (args.length < required) {
      _fail(
        caller.id,
        'recursor application for "${data.id}" is under-applied: '
        '${args.length} argument(s), needs $required',
        left: recursor,
      );
    }
    for (var i = 0; i < paramCount; i++) {
      _walk(args[i], depth, strict);
    }
    _walk(args[motiveIndex], depth, strict);
    for (var i = indexStart; i < methodStart; i++) {
      _walk(args[i], depth, strict);
    }
    final scrutinee = args[scrutineeIndex];
    final source = _isSubtermSource(scrutinee, depth, strict);
    for (var i = 0; i < recursor.branches.length; i++) {
      final ctorName = recursor.branches[i];
      final ctor = _findCtor(data, ctorName);
      if (ctor == null) {
        _fail(
          caller.id,
          'recursor branch "$ctorName" has no constructor in "${data.id}"',
          left: recursor,
        );
      }
      _walkMethod(
        args[methodStart + i],
        depth,
        strict,
        ctor.args.length,
        source,
      );
    }
    for (var i = scrutineeIndex; i < args.length; i++) {
      _walk(args[i], depth, strict);
    }
  }

  void _walkMutualRecursorApp(
    TMutualRec recursor,
    List<Term> args,
    int depth,
    Set<int> strict,
  ) {
    final block = <DataDecl>[];
    for (final id in recursor.members) {
      final data = globals.data[id];
      if (data == null) {
        _fail(
          caller.id,
          'mutual recursor names unknown inductive "$id"',
          left: recursor,
        );
      }
      block.add(data);
    }
    final eliminated = globals.data[recursor.member];
    if (eliminated == null) {
      _fail(
        caller.id,
        'mutual recursor names unknown eliminated member "${recursor.member}"',
        left: recursor,
      );
    }
    if (block.isEmpty) {
      _fail(caller.id, 'mutual recursor has no block members', left: recursor);
    }
    if (!recursor.members.contains(recursor.member)) {
      _fail(
        caller.id,
        'mutual recursor eliminated member "${recursor.member}" is not in '
        'the block member list',
        left: recursor,
      );
    }
    for (final sort in recursor.motiveSorts) {
      if (sort != null) _walk(sort, depth, strict);
    }
    final ctors = <CtorDecl>[for (final data in block) ...data.ctors];
    if (hasSharedMutualParams(block)) {
      final shared = block.first;
      final paramCount = shared.paramCount;
      final motiveStart = paramCount;
      final indexStart = motiveStart + recursor.members.length;
      final methodStart = indexStart + eliminated.indexCount;
      final scrutineeIndex = methodStart + recursor.branches.length;
      final required = scrutineeIndex + 1;
      if (args.length < required) {
        _fail(
          caller.id,
          'mutual recursor application is under-applied: ${args.length} '
          'argument(s), needs $required',
          left: recursor,
        );
      }
      for (var i = 0; i < paramCount; i++) {
        _walk(args[i], depth, strict);
      }
      for (var i = motiveStart; i < indexStart; i++) {
        _walk(args[i], depth, strict);
      }
      for (var i = indexStart; i < methodStart; i++) {
        _walk(args[i], depth, strict);
      }
      if (recursor.branches.length != ctors.length) {
        _fail(
          caller.id,
          'mutual recursor branch list has ${recursor.branches.length} '
          'entries; the block has ${ctors.length} constructors',
          left: recursor,
        );
      }
      final scrutinee = args[scrutineeIndex];
      final source = _isSubtermSource(scrutinee, depth, strict);
      for (var i = 0; i < recursor.branches.length; i++) {
        final ctorName = recursor.branches[i];
        if (ctors[i].name != ctorName) {
          _fail(
            caller.id,
            'mutual recursor branch $i is "$ctorName"; the block order is '
            '"${ctors[i].name}"',
            left: recursor,
          );
        }
        _walkMethod(
          args[methodStart + i],
          depth,
          strict,
          ctors[i].args.length,
          source,
        );
      }
      for (var i = scrutineeIndex; i < args.length; i++) {
        _walk(args[i], depth, strict);
      }
      return;
    }
    final motiveStart = 0;
    final methodStart = block.length;
    final paramStart = methodStart + ctors.length;
    final indexStart = paramStart + eliminated.paramCount;
    final scrutineeIndex = indexStart + eliminated.indexCount;
    final required = scrutineeIndex + 1;
    if (args.length < required) {
      _fail(
        caller.id,
        'mutual recursor application is under-applied: ${args.length} '
        'argument(s), needs $required',
        left: recursor,
      );
    }
    for (var i = motiveStart; i < methodStart; i++) {
      _walk(args[i], depth, strict);
    }
    for (var i = paramStart; i < scrutineeIndex; i++) {
      _walk(args[i], depth, strict);
    }
    if (recursor.branches.length != ctors.length) {
      _fail(
        caller.id,
        'mutual recursor branch list has ${recursor.branches.length} '
        'entries; the block has ${ctors.length} constructors',
        left: recursor,
      );
    }
    final scrutinee = args[scrutineeIndex];
    final source = _isSubtermSource(scrutinee, depth, strict);
    final owners = <DataDecl>[
      for (final data in block)
        for (var i = 0; i < data.ctors.length; i++) data,
    ];
    for (var i = 0; i < recursor.branches.length; i++) {
      final ctorName = recursor.branches[i];
      if (ctors[i].name != ctorName) {
        _fail(
          caller.id,
          'mutual recursor branch $i is "$ctorName"; the block order is '
          '"${ctors[i].name}"',
          left: recursor,
        );
      }
      _walkPerMemberMethod(
        args[methodStart + i],
        depth,
        strict,
        owners[i].paramCount,
        ctors[i].args.length,
        source,
      );
    }
    for (var i = scrutineeIndex; i < args.length; i++) {
      _walk(args[i], depth, strict);
    }
  }

  CtorDecl? _findCtor(DataDecl data, String name) {
    for (final ctor in data.ctors) {
      if (ctor.name == name) return ctor;
    }
    return null;
  }

  void _walkPerMemberMethod(
    Term method,
    int depth,
    Set<int> strict,
    int ownerParamCount,
    int ctorArgCount,
    bool source,
  ) {
    var term = method;
    var currentDepth = depth;
    var currentStrict = strict;
    for (var i = 0; i < ownerParamCount; i++) {
      if (term is! TLam) {
        _fail(
          caller.id,
          'mutual recursor method for a member with $ownerParamCount '
          'parameter(s) and a constructor with $ctorArgCount argument(s) '
          'has only $i leading lambda binder(s)',
          left: method,
        );
      }
      _walk(term.domain, currentDepth, currentStrict);
      term = term.body;
      currentDepth++;
    }
    for (var i = 0; i < ctorArgCount; i++) {
      if (term is! TLam) {
        final bound = ownerParamCount + i;
        _fail(
          caller.id,
          'mutual recursor method for a member with $ownerParamCount '
          'parameter(s) and a constructor with $ctorArgCount argument(s) '
          'has only $bound leading lambda binder(s)',
          left: method,
        );
      }
      _walk(term.domain, currentDepth, currentStrict);
      if (source) {
        currentStrict = {...currentStrict, currentDepth};
      }
      term = term.body;
      currentDepth++;
    }
    _walk(term, currentDepth, currentStrict);
  }

  void _walkMethod(
    Term method,
    int depth,
    Set<int> strict,
    int ctorArgCount,
    bool source,
  ) {
    var term = method;
    var currentDepth = depth;
    var currentStrict = strict;
    for (var i = 0; i < ctorArgCount; i++) {
      if (term is! TLam) {
        _fail(
          caller.id,
          'recursor method for a constructor with $ctorArgCount argument(s) '
          'has only $i leading lambda binder(s)',
          left: method,
        );
      }
      _walk(term.domain, currentDepth, currentStrict);
      if (source) {
        currentStrict = {...currentStrict, currentDepth};
      }
      term = term.body;
      currentDepth++;
    }
    _walk(term, currentDepth, currentStrict);
  }
}
