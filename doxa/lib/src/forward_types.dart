/// Internal types shared by the elaborator and the declaration-order driver.
library;

import 'surface.dart' show DoxaSpan;

/// A declaration elaboration reached a dependency that can resolve later in
/// the same declaration list.
///
/// The driver catches this and retries the declaration after later
/// declarations in the list have resolved. It is never shown to users.
final class DeferredForwardDependency implements Exception {
  /// The missing class name, or the parent instance class name.
  final String className;

  /// The source span of the dependency reference.
  final DoxaSpan span;

  /// Whether the dependency is a parent instance rather than a class.
  final bool isParentInstance;

  /// Creates a deferred-forward-dependency signal.
  const DeferredForwardDependency(
    this.className,
    this.span, {
    this.isParentInstance = false,
  });

  @override
  String toString() =>
      'DeferredForwardDependency($className @ $span, '
      'parentInstance: $isParentInstance)';
}

/// Forward-resolution context supplied to one declaration elaboration attempt.
final class ForwardAttempt {
  /// Typeclass names declared somewhere in the same declaration list.
  final Set<String> candidateClasses;

  /// Whether a missing direct parent instance may still be supplied by
  /// another impl declaration in the same list.
  final bool deferParentInstances;

  /// Creates a forward-attempt context.
  const ForwardAttempt({
    required this.candidateClasses,
    this.deferParentInstances = false,
  });
}
