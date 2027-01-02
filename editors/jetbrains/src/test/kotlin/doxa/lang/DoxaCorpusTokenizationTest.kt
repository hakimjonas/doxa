package doxa.lang

import doxa.lang.DoxaHighlightVisitor.LexicalKind
import doxa.lang.DoxaHighlightVisitor.LexicalToken
import java.io.File
import java.security.MessageDigest
import org.junit.Assert.assertEquals
import org.junit.Assert.assertTrue
import org.junit.Test

/**
 * Pinned-corpus checks for the JetBrains lexical classifier.
 *
 * The corpus is `editors/test-fixtures/doxa-corpus.txt`, pinned from
 * tree-sitter-doxa at
 * `4ce01ca55969e00abc4c79b1c3b0a8ef3d68b22b`. Strings, sorts, and `Quot`
 * are supplied by LSP semantic tokens, not this lexical classifier.
 */
class DoxaCorpusTokenizationTest {

    private data class CorpusCase(val title: String, val code: String)

    private val cases: List<CorpusCase> by lazy { loadCorpus() }
    private val byTitle: Map<String, String> by lazy {
        cases.associate { it.title to it.code }
    }

    private fun loadCorpus(): List<CorpusCase> {
        val file = File("../test-fixtures/doxa-corpus.txt")
        assertTrue("missing fixture: ${file.absolutePath}", file.isFile)
        val bytes = file.readBytes()
        val digest = MessageDigest.getInstance("SHA-256")
            .digest(bytes)
            .joinToString("") { "%02x".format(it.toInt() and 0xff) }
        assertEquals(FIXTURE_SHA256, digest)

        val lines = bytes.toString(Charsets.UTF_8).split("\n")
        val result = mutableListOf<CorpusCase>()
        var i = 0
        while (i < lines.size) {
            if (lines[i] != "==================") {
                i++
                continue
            }
            assertEquals("header at line ${i + 1}", "==================", lines[i + 2])
            val title = lines[i + 1]
            var j = i + 3
            while (j < lines.size && lines[j].isEmpty()) j++
            val codeLines = mutableListOf<String>()
            while (j < lines.size && lines[j] != "---") {
                codeLines.add(lines[j])
                j++
            }
            assertTrue("missing --- after $title", j < lines.size)
            while (codeLines.isNotEmpty() && codeLines.last().isEmpty()) {
                codeLines.removeAt(codeLines.size - 1)
            }
            result.add(CorpusCase(title, codeLines.joinToString("\n")))
            i = j + 1
        }
        return result
    }

    private fun tokenTexts(code: String, tokens: List<LexicalToken>): List<String> =
        tokens.map { code.substring(it.start, it.end) }

    private fun tokenTexts(code: String, kind: LexicalKind): List<String> =
        tokenTexts(
            code,
            DoxaHighlightVisitor.tokenize(code).filter { it.kind == kind },
        )

    @Test
    fun corpusFixtureHasPinnedHashAnd65Cases() {
        assertEquals(65, cases.size)
    }

    @Test
    fun lexicalClassifierEmitsCommentsOperatorsKeywordsAndNumbersAcrossCorpus() {
        val seen = mutableSetOf<LexicalKind>()
        for (corpusCase in cases) {
            for (token in DoxaHighlightVisitor.tokenize(corpusCase.code)) {
                assertTrue(token.start >= 0)
                assertTrue(token.end <= corpusCase.code.length)
                assertTrue(token.end > token.start)
                seen.add(token.kind)
            }
        }
        assertEquals(
            setOf(
                LexicalKind.LINE_COMMENT,
                LexicalKind.BLOCK_COMMENT,
                LexicalKind.OPERATOR,
                LexicalKind.KEYWORD,
                LexicalKind.NUMBER,
            ),
            seen,
        )
    }

    @Test
    fun commentCasesEndBlockCommentsAtFirstClose() {
        val lineComment = byTitle.getValue("line comment")
        assertEquals(listOf("// line comment"), tokenTexts(lineComment, LexicalKind.LINE_COMMENT))
        assertEquals(listOf("val"), tokenTexts(lineComment, LexicalKind.KEYWORD))

        val inlineNested = byTitle.getValue("inline nested block comment")
        assertEquals(
            listOf("/* trailing /* nested */"),
            tokenTexts(inlineNested, LexicalKind.BLOCK_COMMENT),
        )

        val nestedBlock = byTitle.getValue("nested block comments")
        assertEquals(
            listOf("/* outer /* inner */"),
            tokenTexts(nestedBlock, LexicalKind.BLOCK_COMMENT),
        )
    }

    @Test
    fun stringsSortsAndQuotEmitNoLexicalToken() {
        assertTrue(DoxaHighlightVisitor.tokenize("\"nat.doxa\"").isEmpty())
        assertTrue(DoxaHighlightVisitor.tokenize("Type Prop SProp Quot").isEmpty())

        val plainImport = byTitle.getValue("plain import")
        val importTokens = DoxaHighlightVisitor.tokenize(plainImport)
        assertTrue(importTokens.all { it.kind == LexicalKind.KEYWORD })
        assertEquals(listOf("import"), tokenTexts(plainImport, importTokens))
    }

    @Test
    fun mkLiftAndReflAreKeywordsInJetBrains() {
        val text = "mk lift refl"
        val tokens = DoxaHighlightVisitor.tokenize(text)
        assertTrue(tokens.all { it.kind == LexicalKind.KEYWORD })
        assertEquals(listOf("mk", "lift", "refl"), tokenTexts(text, tokens))
    }

    @Test
    fun representativeExactTokenChecks() {
        val code = "val x := 42"
        assertEquals(
            listOf(
                LexicalToken(0, 3, LexicalKind.KEYWORD),
                LexicalToken(6, 8, LexicalKind.OPERATOR),
                LexicalToken(9, 11, LexicalKind.NUMBER),
            ),
            DoxaHighlightVisitor.tokenize(code),
        )
    }

    companion object {
        private const val FIXTURE_SHA256 =
            "7cd85ed29ad81d0a2a0bcb76f4bd952221e45e2e2ada414252210aef0c6c9160"
    }
}
