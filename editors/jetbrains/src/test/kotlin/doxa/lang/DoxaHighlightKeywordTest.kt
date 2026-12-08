package doxa.lang

import org.junit.Assert.assertFalse
import org.junit.Assert.assertTrue
import org.junit.Test

/**
 * The keyword mirror.
 *
 * The source of truth is the tree-sitter grammar pinned by
 * `editors/zed/extension.toml` at
 * `76bd7b4925a556b591fce45e7fd17ea0c26befe9`. Its literal tokens that are
 * keywords (not punctuation, sorts, or the qualified path segments `ind`
 * and `sound`) are listed here; the JetBrains lexical highlighter must cover
 * all of them.
 */
class DoxaHighlightKeywordTest {

    private val pinnedGrammarKeywords = listOf(
        "val", "fun", "data", "type", "match", "case", "returning",
        "import", "and", "by", "opaque", "rec", "struct", "decreases",
        "decreasing_by", "as", "typeclass", "impl", "theorem", "calc",
        "intro", "exact", "apply", "refl", "rewrite", "induction",
        "revert", "simp", "cases", "constructor", "auto", "omega",
        "trivial", "have", "mk", "lift",
    )

    @Test
    fun mirrorsThePinnedGrammarKeywords() {
        for (keyword in pinnedGrammarKeywords) {
            assertTrue(
                "missing keyword mirror entry: $keyword",
                keyword in DoxaHighlightVisitor.KEYWORDS,
            )
        }
    }

    @Test
    fun leavesNonKeywordsOutOfTheMirror() {
        // `Vec.ind` and `Quot.sound` are qualified path segments, not
        // standalone keywords. `where` and `with` are not grammar tokens.
        // The sorts are highlighted by their own pattern.
        for (word in listOf("ind", "sound", "where", "with", "Type", "Prop", "SProp", "Quot")) {
            assertFalse("$word is not a keyword", word in DoxaHighlightVisitor.KEYWORDS)
        }
    }
}
