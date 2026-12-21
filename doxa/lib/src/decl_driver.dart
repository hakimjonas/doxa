/// Shared dependency-order driver for declaration lists.
///
/// A typeclass declaration may name a parent class declared later in the
/// same list, and an impl declaration may name a class or direct parent
/// instances declared later in the same list. Every declaration-list
/// pipeline runs through this driver so acceptance, diagnostics, and state
/// order agree.
library;

import 'elab.dart'
    show
        ClassInfo,
        DataDecl,
        NoInstanceFound,
        TopBinding,
        TopEnv,
        TypeclassUnsupported,
        UnknownTypeclass,
        mergeClassRegistry,
        mergeNamespace;
import 'forward_types.dart';
import 'surface.dart';

/// The resolution category of one top-level declaration.
enum DeclSlotKind {
  /// An ordinary declaration (or an import handled by the caller).
  ordinary,

  /// A `typeclass` declaration.
  typeclass,

  /// An `impl` declaration.
  impl,
}

/// The environment contribution of one committed declaration.
final class DeclEnvDelta {
  /// Finalized top-level bindings added by the declaration.
  final List<TopBinding> bindings;

  /// Inductive declarations added by the declaration.
  final List<DataDecl> dataDecls;

  /// Typeclass-registry updates.
  final Map<String, ClassInfo> classRegistry;

  /// Namespace updates.
  final Map<String, Set<String>> namespaceBindings;

  /// Creates an environment delta.
  const DeclEnvDelta({
    this.bindings = const <TopBinding>[],
    this.dataDecls = const <DataDecl>[],
    this.classRegistry = const <String, ClassInfo>{},
    this.namespaceBindings = const <String, Set<String>>{},
  });

  /// An empty delta.
  static const empty = DeclEnvDelta();
}

/// Apply [deltas] to [base] in order, returning the combined environment.
TopEnv applyEnvDeltas(TopEnv base, Iterable<DeclEnvDelta> deltas) {
  final bindings = <TopBinding>[...base.bindings];
  final dataDecls = <DataDecl>[...base.dataDecls];
  var classRegistry = Map<String, ClassInfo>.from(base.classRegistry);
  var namespaceBindings = base.namespaceBindings;
  for (final delta in deltas) {
    bindings.addAll(delta.bindings);
    dataDecls.addAll(delta.dataDecls);
    classRegistry = mergeClassRegistry(classRegistry, delta.classRegistry);
    namespaceBindings = mergeNamespace(
      namespaceBindings,
      delta.namespaceBindings,
    );
  }
  return TopEnv(
    bindings,
    dataDecls,
    classRegistry,
    namespaceBindings,
    base.importState,
  );
}

/// The result of one declaration attempt.
sealed class DeclAttemptOutcome<R> {
  const DeclAttemptOutcome();
}

/// The declaration elaborated and passed checking.
final class DeclAttemptSuccess<R> extends DeclAttemptOutcome<R> {
  /// Caller-defined result payload.
  final R payload;

  /// Environment contribution to install.
  final DeclEnvDelta delta;

  /// Creates a success outcome.
  const DeclAttemptSuccess(this.payload, this.delta);
}

/// The declaration failed permanently with [error].
final class DeclAttemptFailure<R> extends DeclAttemptOutcome<R> {
  /// The thrown error object.
  final Object error;

  /// Caller-defined failure payload, when the pipeline records one.
  final R? payload;

  /// Creates a failure outcome.
  const DeclAttemptFailure(this.error, {this.payload});
}

/// The callback that elaborates and checks one declaration.
typedef DeclAttempt<R> =
    DeclAttemptOutcome<R> Function({
      required int index,
      required SDecl decl,
      required TopEnv env,
      required TopEnv committedEnv,
      required ForwardAttempt? forward,
    });

/// One declaration's final state after the driver finishes.
final class DeclDriverSlot<R> {
  /// Zero-based declaration index in the whole program (including [baseIndex]).
  final int index;

  /// The surface declaration.
  final SDecl decl;

  /// The declaration's resolution category.
  final DeclSlotKind kind;

  /// Whether the declaration committed to the environment.
  final bool committed;

  /// Whether the declaration failed.
  final bool failed;

  /// The caller payload on success or recorded failure.
  final R? payload;

  /// The permanent error when one was reported.
  final Object? error;

  /// The environment contribution, empty unless [committed].
  final DeclEnvDelta delta;

  /// Later declaration indices this declaration may resolve from.
  final Set<int> forwardDependencies;

  /// Typeclass names of later declarations this declaration may resolve from.
  final Set<String> forwardTypeclassDependencies;

  /// Impl class names of later declarations that may provide a parent.
  final Set<String> forwardImplDependencies;

  /// Creates a slot result.
  const DeclDriverSlot({
    required this.index,
    required this.decl,
    required this.kind,
    required this.committed,
    required this.failed,
    required this.payload,
    required this.error,
    required this.delta,
    required this.forwardDependencies,
    required this.forwardTypeclassDependencies,
    required this.forwardImplDependencies,
  });
}

/// The complete result of running the declaration-order driver.
final class DeclDriverResult<R> {
  /// One slot per input declaration, in source order.
  final List<DeclDriverSlot<R>> slots;

  /// Creates a driver result.
  const DeclDriverResult(this.slots);

  /// The first failed slot carrying an error in source order, or null.
  DeclDriverSlot<R>? get firstErrorSlot {
    for (final slot in slots) {
      if (slot.failed && slot.error != null) return slot;
    }
    return null;
  }
}

enum _SlotState { unprocessed, pending, committed, failed }

final class _Slot<R> {
  final int localIndex;
  final SDecl decl;
  final DeclSlotKind kind;
  final Set<int> allowedLaterLocal;
  final Set<String> forwardTypeclassDependencies;
  final Set<String> forwardImplDependencies;
  _SlotState state = _SlotState.unprocessed;
  R? payload;
  Object? error;
  DeclEnvDelta delta = DeclEnvDelta.empty;

  _Slot(
    this.localIndex,
    this.decl,
    this.kind,
    this.allowedLaterLocal,
    this.forwardTypeclassDependencies,
    this.forwardImplDependencies,
  );
}

final class _ForwardDeps {
  final Set<int> indices;
  final Set<String> typeclassNames;
  final Set<String> implNames;

  const _ForwardDeps(this.indices, this.typeclassNames, this.implNames);
}

final class _DeclMeta {
  final String? typeclassName;
  final List<(String, DoxaSpan)> parentRefs;
  final String? implClassName;
  final List<String> implConstraintClasses;

  const _DeclMeta({
    this.typeclassName,
    this.parentRefs = const [],
    this.implClassName,
    this.implConstraintClasses = const [],
  });
}

/// Drives dependency-order elaboration over one declaration list.
final class DeclarationDriver<R> {
  /// The declarations in source order.
  final List<SDecl> decls;

  /// Initial environment (imports, prelude, or a reused prefix).
  final TopEnv baseEnv;

  /// Per-declaration elaboration and checking callback.
  final DeclAttempt<R> attempt;

  /// Index offset of [decls] in the caller's declaration list.
  final int baseIndex;

  late final List<_DeclMeta> _metas;
  late final Set<String> _candidateClasses;
  late final Map<String, List<String>> _parentGraph;
  late final List<_Slot<R>> _slots;

  /// Creates a driver for [decls].
  DeclarationDriver({
    required this.decls,
    required this.baseEnv,
    required this.attempt,
    this.baseIndex = 0,
  });

  /// Run the driver to completion and return source-order slots.
  DeclDriverResult<R> run() {
    _prepare();
    for (var i = 0; i < decls.length; i++) {
      final slot = _slots[i];
      _attemptSlot(slot, finalAttempt: false, initial: true);
      _resolvePending();
    }
    _failSuperclassCycles();
    _resolvePending();
    var progressed = true;
    while (progressed) {
      progressed = false;
      for (var i = 0; i < decls.length; i++) {
        final slot = _slots[i];
        if (slot.state != _SlotState.pending) continue;
        _attemptSlot(slot, finalAttempt: true, initial: false);
        if (slot.state == _SlotState.committed) progressed = true;
      }
      if (progressed) _resolvePending();
    }
    _suppressFailedForwardDependencies();
    return DeclDriverResult([
      for (var i = 0; i < decls.length; i++) _resultSlot(_slots[i]),
    ]);
  }

  void _prepare() {
    _metas = [for (final decl in decls) _metaOf(decl)];
    _candidateClasses = <String>{
      for (final meta in _metas)
        if (meta.typeclassName != null) meta.typeclassName!,
    };
    _parentGraph = <String, List<String>>{};
    void addClass(String name, List<String> parents) {
      final existing = _parentGraph[name];
      if (existing == null) {
        _parentGraph[name] = parents;
      } else if (existing.isEmpty && parents.isNotEmpty) {
        _parentGraph[name] = parents;
      }
    }

    for (final entry in baseEnv.classRegistry.entries) {
      addClass(entry.key, [
        for (final parent in entry.value.superclasses) parent.className,
      ]);
    }
    for (final meta in _metas) {
      final name = meta.typeclassName;
      if (name != null) {
        addClass(name, [for (final ref in meta.parentRefs) ref.$1]);
      }
    }
    _slots = [for (var i = 0; i < decls.length; i++) _slotFor(i)];
  }

  _Slot<R> _slotFor(int i) {
    final deps = _allowedLater(i, _metas[i]);
    return _Slot<R>(
      i,
      decls[i],
      _kindOf(decls[i]),
      deps.indices,
      deps.typeclassNames,
      deps.implNames,
    );
  }

  _DeclMeta _metaOf(SDecl decl) {
    final kind = decl.kind;
    if (kind is STypeclassKind) {
      return _DeclMeta(
        typeclassName: kind.name,
        parentRefs: [
          for (final parent in kind.superclasses)
            (_classRefName(parent), parent.span),
        ],
      );
    }
    if (kind is SImplKind) {
      return _DeclMeta(
        implClassName: _classRefName(kind.typeclassRef),
        implConstraintClasses: [
          for (final tp in kind.typeParams)
            for (final constraint in tp.constraints) _classRefName(constraint),
        ],
      );
    }
    return const _DeclMeta();
  }

  DeclSlotKind _kindOf(SDecl decl) {
    if (decl.kind is STypeclassKind) return DeclSlotKind.typeclass;
    if (decl.kind is SImplKind) return DeclSlotKind.impl;
    return DeclSlotKind.ordinary;
  }

  Set<String> _ancestors(String name) {
    final result = <String>{};
    void walk(String current) {
      final parents = _parentGraph[current] ?? const <String>[];
      for (final parent in parents) {
        if (result.add(parent)) walk(parent);
      }
    }

    walk(name);
    return result;
  }

  Set<String> _descendantsOf(Set<String> targets) {
    final allClasses = <String>{
      ..._parentGraph.keys,
      ...baseEnv.classRegistry.keys,
      ...targets,
    };
    final result = <String>{};
    for (final candidate in allClasses) {
      if (targets.contains(candidate) ||
          _ancestors(candidate).any(targets.contains)) {
        result.add(candidate);
      }
    }
    return result;
  }

  _ForwardDeps _allowedLater(int index, _DeclMeta meta) {
    final allowed = <int>{};
    if (meta.typeclassName != null) {
      final needed = _ancestors(meta.typeclassName!);
      for (var j = index + 1; j < decls.length; j++) {
        final other = _metas[j];
        if (other.typeclassName != null &&
            needed.contains(other.typeclassName)) {
          allowed.add(j);
        }
      }
      return _ForwardDeps(allowed, needed, const <String>{});
    }
    final className = meta.implClassName;
    if (className == null) {
      return const _ForwardDeps(<int>{}, <String>{}, <String>{});
    }
    final directParents = <String>{...?_parentGraph[className]};
    final targets = <String>{...directParents};
    Set<String> providers() {
      final result = _descendantsOf(targets);
      result.remove(className);
      return result;
    }

    var providerClasses = providers();
    var changed = true;
    while (changed) {
      changed = false;
      for (var j = 0; j < decls.length; j++) {
        final other = _metas[j];
        final otherClass = other.implClassName;
        if (otherClass == null || !providerClasses.contains(otherClass)) {
          continue;
        }
        for (final constraint in other.implConstraintClasses) {
          if (targets.add(constraint)) changed = true;
        }
      }
      if (changed) {
        providerClasses = providers();
      }
    }
    final neededClasses = <String>{className, ..._ancestors(className)};
    for (final target in targets) {
      neededClasses.add(target);
      neededClasses.addAll(_ancestors(target));
    }
    neededClasses.addAll(providerClasses);
    for (var j = index + 1; j < decls.length; j++) {
      final other = _metas[j];
      if (other.typeclassName != null &&
          neededClasses.contains(other.typeclassName)) {
        allowed.add(j);
      } else if (other.implClassName != null &&
          providerClasses.contains(other.implClassName)) {
        allowed.add(j);
      }
    }
    return _ForwardDeps(allowed, {
      ...neededClasses,
      ...providerClasses,
    }, providerClasses);
  }

  TopEnv _buildEnv({required int visibleFor, required bool restrict}) {
    final bindings = <TopBinding>[...baseEnv.bindings];
    final dataDecls = <DataDecl>[...baseEnv.dataDecls];
    var classRegistry = Map<String, ClassInfo>.from(baseEnv.classRegistry);
    var namespaceBindings = baseEnv.namespaceBindings;
    for (var j = 0; j < decls.length; j++) {
      final slot = _slots[j];
      if (slot.state != _SlotState.committed) continue;
      if (restrict &&
          visibleFor >= 0 &&
          j > visibleFor &&
          !_slots[visibleFor].allowedLaterLocal.contains(j)) {
        continue;
      }
      bindings.addAll(slot.delta.bindings);
      dataDecls.addAll(slot.delta.dataDecls);
      classRegistry = mergeClassRegistry(
        classRegistry,
        slot.delta.classRegistry,
      );
      namespaceBindings = mergeNamespace(
        namespaceBindings,
        slot.delta.namespaceBindings,
      );
    }
    return TopEnv(
      bindings,
      dataDecls,
      classRegistry,
      namespaceBindings,
      baseEnv.importState,
    );
  }

  bool _anyOtherImplUnresolved(_Slot<R> slot) {
    for (final other in _slots) {
      if (other.localIndex == slot.localIndex) continue;
      if (other.kind != DeclSlotKind.impl) continue;
      if (other.state == _SlotState.unprocessed ||
          other.state == _SlotState.pending) {
        return true;
      }
    }
    return false;
  }

  void _attemptSlot(
    _Slot<R> slot, {
    required bool finalAttempt,
    required bool initial,
  }) {
    final env = _buildEnv(visibleFor: slot.localIndex, restrict: true);
    final committedEnv = _buildEnv(
      visibleFor: slot.localIndex,
      restrict: false,
    );
    ForwardAttempt? forward;
    if (!finalAttempt && slot.kind != DeclSlotKind.ordinary) {
      forward = ForwardAttempt(
        candidateClasses: _candidateClasses,
        deferParentInstances:
            slot.kind == DeclSlotKind.impl && _anyOtherImplUnresolved(slot),
      );
    }
    try {
      final outcome = attempt(
        index: baseIndex + slot.localIndex,
        decl: slot.decl,
        env: env,
        committedEnv: committedEnv,
        forward: forward,
      );
      switch (outcome) {
        case DeclAttemptSuccess(:final payload, :final delta):
          slot.state = _SlotState.committed;
          slot.payload = payload;
          slot.delta = delta;
          slot.error = null;
        case DeclAttemptFailure(:final error, :final payload):
          slot.state = _SlotState.failed;
          slot.error = error;
          slot.payload = payload;
          slot.delta = DeclEnvDelta.empty;
      }
    } on DeferredForwardDependency {
      slot.state = _SlotState.pending;
    }
  }

  void _resolvePending() {
    var progressed = true;
    while (progressed) {
      progressed = false;
      for (var i = 0; i < _slots.length; i++) {
        final slot = _slots[i];
        if (slot.state != _SlotState.pending) continue;
        _attemptSlot(slot, finalAttempt: false, initial: false);
        if (slot.state == _SlotState.committed) progressed = true;
      }
    }
  }

  void _failSuperclassCycles() {
    final pendingByName = <String, _Slot<R>>{};
    for (final slot in _slots) {
      if (slot.state != _SlotState.pending ||
          slot.kind != DeclSlotKind.typeclass) {
        continue;
      }
      final name = _metas[slot.localIndex].typeclassName;
      if (name != null) pendingByName.putIfAbsent(name, () => slot);
    }
    if (pendingByName.isEmpty) return;
    final color = <int, int>{};
    final stack = <_Slot<R>>[];
    final stackNames = <String>[];
    void visit(_Slot<R> slot) {
      final id = slot.localIndex;
      color[id] = 1;
      stack.add(slot);
      stackNames.add(_metas[id].typeclassName!);
      for (final ref in _metas[id].parentRefs) {
        final target = pendingByName[ref.$1];
        if (target == null) continue;
        final tid = target.localIndex;
        final state = color[tid] ?? 0;
        if (state == 1) {
          final start = stack.indexWhere((s) => s.localIndex == tid);
          if (start >= 0) {
            final cycleNames = [...stackNames.sublist(start), ref.$1];
            final error = TypeclassUnsupported(
              ref.$2,
              reason: 'superclass cycle: ${cycleNames.join(" -> ")}',
            );
            for (var k = start; k < stack.length; k++) {
              final member = stack[k];
              member.state = _SlotState.failed;
              member.payload = null;
              member.delta = DeclEnvDelta.empty;
              member.error = null;
            }
            slot.error = error;
          }
        } else if (state == 0) {
          visit(target);
        }
      }
      stack.removeLast();
      stackNames.removeLast();
      color[id] = 2;
    }

    for (final slot in _slots) {
      if (slot.state != _SlotState.pending ||
          slot.kind != DeclSlotKind.typeclass) {
        continue;
      }
      final id = slot.localIndex;
      if ((color[id] ?? 0) == 0) visit(slot);
    }
  }

  void _suppressFailedForwardDependencies() {
    var changed = true;
    while (changed) {
      changed = false;
      for (final slot in _slots) {
        if (slot.kind == DeclSlotKind.ordinary ||
            slot.state != _SlotState.failed ||
            slot.error == null) {
          continue;
        }
        final failedTypeclassNames = <String>{};
        for (final other in _slots) {
          if (other.localIndex == slot.localIndex ||
              other.state != _SlotState.failed) {
            continue;
          }
          final meta = _metas[other.localIndex];
          if (other.kind == DeclSlotKind.typeclass &&
              meta.typeclassName != null) {
            failedTypeclassNames.add(meta.typeclassName!);
          }
        }
        final error = slot.error;
        var suppress = false;
        if (error is UnknownTypeclass) {
          suppress = failedTypeclassNames.contains(error.className);
        } else if (error is NoInstanceFound) {
          suppress = failedTypeclassNames.contains(error.className);
          if (!suppress) {
            for (final local in slot.allowedLaterLocal) {
              final other = _slots[local];
              if (other.state == _SlotState.failed &&
                  other.kind == DeclSlotKind.impl) {
                suppress = true;
                break;
              }
            }
          }
        }
        if (suppress) {
          slot.error = null;
          slot.payload = null;
          changed = true;
        }
      }
    }
  }

  DeclDriverSlot<R> _resultSlot(_Slot<R> slot) => DeclDriverSlot(
    index: baseIndex + slot.localIndex,
    decl: slot.decl,
    kind: slot.kind,
    committed: slot.state == _SlotState.committed,
    failed: slot.state == _SlotState.failed,
    payload: slot.payload,
    error: slot.error,
    delta: slot.delta,
    forwardDependencies: {
      for (final local in slot.allowedLaterLocal) baseIndex + local,
    },
    forwardTypeclassDependencies: slot.forwardTypeclassDependencies,
    forwardImplDependencies: slot.forwardImplDependencies,
  );
}

String _classRefName(SExpr ref) => switch (ref.kind) {
  SIdentKind(:final name) => name,
  SLevelAppKind(:final target) => _classRefName(target),
  SAppKind(:final fn) => _classRefName(fn),
  SDotKind(:final qualifier, :final name) =>
    '${_classRefName(qualifier)}.$name',
  _ => '<expression>',
};
