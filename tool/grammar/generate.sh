#!/usr/bin/env sh
# Regenerates the tree-sitter-doxa grammar from the IR in this directory.
#
# Flow (see PLAN-doxa-phase-t.md T2/T3): edit doxa.ir.json here, run this
# script, and commit both repositories together, referencing each other's
# commit in the messages.
#
# Environment:
#   RUMIL_GRAMMARS    path to the rumil_grammars package
#                     (default: ~/google/rumil-dart/rumil_grammars)
#   TREE_SITTER_DOXA  path to the tree-sitter-doxa repository
#                     (default: ~/examples/tree-sitter-doxa)
set -eu

RUMIL_GRAMMARS="${RUMIL_GRAMMARS:-$HOME/google/rumil-dart/rumil_grammars}"
TREE_SITTER_DOXA="${TREE_SITTER_DOXA:-$HOME/examples/tree-sitter-doxa}"

here="$(cd "$(dirname "$0")" && pwd)"
doxa_root="$(cd "$here/../.." && pwd)"
ir="$here/doxa.ir.json"

test -d "$RUMIL_GRAMMARS" || {
  echo "generate.sh: rumil_grammars not found at $RUMIL_GRAMMARS" >&2
  echo 'generate.sh: set RUMIL_GRAMMARS to the package checkout' >&2
  exit 1
}
test -d "$TREE_SITTER_DOXA" || {
  echo "generate.sh: tree-sitter-doxa not found at $TREE_SITTER_DOXA" >&2
  echo 'generate.sh: set TREE_SITTER_DOXA to the repository checkout' >&2
  exit 1
}

# Emit src/grammar.json from the IR (validated inside the generator).
(cd "$RUMIL_GRAMMARS" && dart run bin/rumil_grammars.dart \
  --input "$ir" --out "$TREE_SITTER_DOXA/src")

# Regenerate the parser and run the corpus tests. The grammar path is
# passed explicitly: the repository has no root grammar.js, the JSON
# emitted above is the source of truth. tree-sitter test reads
# test/corpus, so the repository's corpus/doxa.txt is copied there.
cd "$TREE_SITTER_DOXA"
tree-sitter generate src/grammar.json
mkdir -p test/corpus
cp corpus/doxa.txt test/corpus/doxa.txt
tree-sitter test

# Write the IR hash pin next to the generated grammar.
if command -v sha256sum >/dev/null 2>&1; then
  ir_hash="$(sha256sum "$ir" | cut -d' ' -f1)"
else
  ir_hash="$(shasum -a 256 "$ir" | cut -d' ' -f1)"
fi
cat > GENERATED_FROM <<EOF
ir-sha256 = "$ir_hash"
generator = "rumil_grammars"
EOF

# Full-parse acceptance: every standard-library file, both example
# directories, and the positive parser fixtures parse without an ERROR or
# MISSING node. The decreasing_by and decreases fixtures also assert the
# keyword nodes, so a silent identifier fallback cannot pass.
acceptance() {
  root="$1"
  for dir in \
    "$root/doxa_stdlib/lib" \
    "$root/doxa_stdlib/example" \
    "$root/example" \
    "$root/doxa_tooling/test/programs/positive"; do
    [ -d "$dir" ] || continue
    for file in $(find "$dir" -name '*.doxa' -type f); do
      out="$(tree-sitter parse "$file" 2>&1)" || {
        echo "acceptance: parse failed: $file" >&2
        exit 1
      }
      if printf '%s\n' "$out" | grep -qE '\(ERROR|\(MISSING'; then
        echo "acceptance: parse error: $file" >&2
        printf '%s\n' "$out" | grep -nE '\(ERROR|\(MISSING' | head -5 >&2
        exit 1
      fi
    done
  done

  for file in \
    "$root/doxa_tooling/test/programs/positive/wf_decreasing_by.doxa" \
    "$root/doxa_tooling/test/programs/positive/wf_nested_sub.doxa"; do
    [ -f "$file" ] || continue
    out="$(tree-sitter parse "$file" 2>&1)"
    printf '%s\n' "$out" | grep -q '(decreasing_by' || {
      echo "acceptance: no decreasing_by node: $file" >&2
      exit 1
    }
    printf '%s\n' "$out" | grep -q '(decreases' || {
      echo "acceptance: no decreases node: $file" >&2
      exit 1
    }
  done

  file="$root/doxa_tooling/test/programs/positive/wf_arithmetic.doxa"
  if [ -f "$file" ]; then
    out="$(tree-sitter parse "$file" 2>&1)"
    printf '%s\n' "$out" | grep -q '(decreases' || {
      echo "acceptance: no decreases node: $file" >&2
      exit 1
    }
  fi
}

acceptance "$doxa_root"

# Sync the query files into the Zed extension (same files, copied; the
# extension consumes its own copies).
zed_ext="$doxa_root/editors/zed/languages/doxa"
if [ -d "$zed_ext" ]; then
  cp queries/highlights.scm queries/brackets.scm queries/indents.scm \
    queries/outline.scm "$zed_ext/"
fi

echo "generate.sh: grammar.json and parser regenerated; corpus, acceptance, and hash pin passed."
