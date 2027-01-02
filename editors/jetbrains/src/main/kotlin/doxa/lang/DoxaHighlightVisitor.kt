package doxa.lang

import com.intellij.codeInsight.daemon.impl.HighlightInfo
import com.intellij.codeInsight.daemon.impl.HighlightVisitor
import com.intellij.codeInsight.daemon.impl.analysis.HighlightInfoHolder
import com.intellij.openapi.editor.DefaultLanguageHighlighterColors
import com.intellij.openapi.editor.colors.TextAttributesKey
import com.intellij.psi.PsiElement
import com.intellij.psi.PsiFile

class DoxaHighlightVisitor : HighlightVisitor {

    private lateinit var holder: HighlightInfoHolder

    enum class LexicalKind {
        LINE_COMMENT,
        BLOCK_COMMENT,
        OPERATOR,
        KEYWORD,
        NUMBER,
    }

    data class LexicalToken(val start: Int, val end: Int, val kind: LexicalKind)

    companion object {
        /**
         * The keyword mirror.
         *
         * The tree-sitter grammar pinned by `editors/zed/extension.toml`
         * (`4ce01ca55969e00abc4c79b1c3b0a8ef3d68b22b`) is the source of truth.
         * These are its declaration, tactic, and expression keywords: the
         * literal tokens that are not punctuation, sorts (`Type`, `Prop`,
         * `SProp`), or the qualified path segments `ind` and `sound`. `where`
         * and `with` are not grammar tokens, so they are absent.
         */
        internal val KEYWORDS: Set<String> = setOf(
            "val", "fun", "data", "type", "match", "case", "returning",
            "import", "and", "by", "opaque", "rec", "struct", "decreases",
            "decreasing_by", "as", "typeclass", "impl", "theorem", "calc",
            "intro", "exact", "apply", "refl", "rewrite", "induction",
            "revert", "simp", "cases", "constructor", "auto", "omega",
            "trivial", "have", "mk", "lift",
        )

        fun TextAttributesKey.asArray() = arrayOf(this)

        internal fun textAttributesKey(kind: LexicalKind): TextAttributesKey = when (kind) {
            LexicalKind.LINE_COMMENT -> DefaultLanguageHighlighterColors.LINE_COMMENT
            LexicalKind.BLOCK_COMMENT -> DefaultLanguageHighlighterColors.BLOCK_COMMENT
            LexicalKind.OPERATOR -> DefaultLanguageHighlighterColors.OPERATION_SIGN
            LexicalKind.KEYWORD -> DefaultLanguageHighlighterColors.KEYWORD
            LexicalKind.NUMBER -> DefaultLanguageHighlighterColors.NUMBER
        }

        internal fun tokenize(text: String): List<LexicalToken> {
            if (text.isEmpty()) return emptyList()
            val tokens = mutableListOf<LexicalToken>()
            var offset = 0
            while (offset < text.length) {
                if (offset > 0 && text[offset - 1].isLetterOrDigit()) {
                    offset++
                    continue
                }

                val remaining = text.substring(offset)
                when {
                    remaining.startsWith("//") -> {
                        val end = text.indexOf('\n', offset).let { if (it == -1) text.length else it }
                        tokens.add(LexicalToken(offset, end, LexicalKind.LINE_COMMENT))
                        offset = end
                    }
                    remaining.startsWith("/*") -> {
                        val end = text.indexOf("*/", offset + 2)
                        if (end != -1) {
                            tokens.add(LexicalToken(offset, end + 2, LexicalKind.BLOCK_COMMENT))
                            offset = end + 2
                        } else offset++
                    }
                    remaining.startsWith(":=") ||
                        remaining.startsWith("->") ||
                        remaining.startsWith("=>") ||
                        remaining.startsWith("<=") ||
                        remaining.startsWith("==") ||
                        remaining.startsWith("++") -> {
                        tokens.add(LexicalToken(offset, offset + 2, LexicalKind.OPERATOR))
                        offset += 2
                    }
                    remaining.first() in "+*=" -> {
                        tokens.add(LexicalToken(offset, offset + 1, LexicalKind.OPERATOR))
                        offset++
                    }
                    remaining.first().isLetter() -> {
                        val wordEnd = findWordEnd(text, offset + 1)
                        val word = text.substring(offset, wordEnd)
                        if (word in KEYWORDS) {
                            tokens.add(LexicalToken(offset, wordEnd, LexicalKind.KEYWORD))
                        }
                        offset = wordEnd
                    }
                    remaining.first().isDigit() -> {
                        val numEnd = findNumberEnd(text, offset)
                        tokens.add(LexicalToken(offset, numEnd, LexicalKind.NUMBER))
                        offset = numEnd
                    }
                    else -> offset++
                }
            }
            return tokens
        }

        private fun findWordEnd(text: String, start: Int): Int {
            var i = start
            while (i < text.length && (text[i].isLetterOrDigit() || text[i] == '_')) i++
            return i
        }

        private fun findNumberEnd(text: String, start: Int): Int {
            var i = start
            while (i < text.length && text[i].isDigit()) i++
            return i
        }
    }

    override fun suitableForFile(file: PsiFile): Boolean =
        file.language is DoxaLanguage

    override fun visit(element: PsiElement) {
        if (element.language !is DoxaLanguage) return
        val file = element.containingFile ?: return
        // HighlightVisitor visits every PSI leaf. The lexical fallback scans
        // the complete source, so running it for each leaf blocks the IDE on
        // larger files while the LSP semantic tokens are still loading.
        if (element !== file) return
        val text = file.text
        if (text.isEmpty()) return

        // Apply instant keyword + comment + number highlighting
        // while the LSP semantic tokens load in the background.
        for (token in tokenize(text)) {
            holder.add(
                HighlightInfo.newHighlightInfo(com.intellij.codeInsight.daemon.impl.HighlightInfoType.INFORMATION)
                    .range(token.start, token.end)
                    .textAttributes(textAttributesKey(token.kind))
                    .create()
            )
        }
    }

    override fun analyze(file: PsiFile, updateWholeFile: Boolean, holder: HighlightInfoHolder, action: Runnable): Boolean {
        if (file.language !is DoxaLanguage) return false
        this.holder = holder
        action.run()
        return true
    }

    override fun clone(): HighlightVisitor = DoxaHighlightVisitor()
}
