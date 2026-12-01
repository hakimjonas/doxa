/// Checker diagnostics.
library;

import 'term.dart';

/// A failed check.
final class CheckerError implements Exception {
  /// The stable diagnostic name, for example `TypeMismatch`.
  final String kind;

  /// The CORE.md rule, for example `CORE 8.2`.
  final String rule;

  /// The human-readable detail.
  final String message;

  /// The declaration id, when known.
  final String? declaration;

  /// The left term involved, when known.
  final Term? left;

  /// The right term involved, when known.
  final Term? right;

  /// Creates a checker error.
  const CheckerError(
    this.kind,
    this.rule,
    this.message, {
    this.declaration,
    this.left,
    this.right,
  });

  @override
  String toString() {
    final buffer = StringBuffer('$kind ($rule)');
    if (declaration != null) buffer.write(' in $declaration');
    buffer.write(': $message');
    if (left != null) buffer.write('\n  left: ${prettyTerm(left!)}');
    if (right != null) buffer.write('\n  right: ${prettyTerm(right!)}');
    return buffer.toString();
  }
}
