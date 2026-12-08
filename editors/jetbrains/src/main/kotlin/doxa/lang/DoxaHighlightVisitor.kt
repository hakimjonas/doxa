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

    companion object {
        /**
         * The keyword mirror.
         *
         * The tree-sitter grammar pinned by `editors/zed/extension.toml`
         * (`76bd7b49…`) is the source of truth. These are its declaration,
         * tactic, and expression keywords: the literal tokens that are not
         * punctuation, sorts (`Type`, `Prop`, `SProp`), or the qualified
         * path segments `ind` and `sound`. `where` and `with` are not grammar
         * tokens, so they are absent.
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
                    holder.add(
                        HighlightInfo.newHighlightInfo(com.intellij.codeInsight.daemon.impl.HighlightInfoType.INFORMATION)
                            .range(offset, end)
                            .textAttributes(DefaultLanguageHighlighterColors.LINE_COMMENT)
                            .create()
                    )
                    offset = end
                }
                remaining.startsWith("/*") -> {
                    val end = text.indexOf("*/", offset + 2)
                    if (end != -1) {
                        holder.add(
                            HighlightInfo.newHighlightInfo(com.intellij.codeInsight.daemon.impl.HighlightInfoType.INFORMATION)
                                .range(offset, end + 2)
                                .textAttributes(DefaultLanguageHighlighterColors.BLOCK_COMMENT)
                                .create()
                        )
                        offset = end + 2
                    } else offset++
                }
                remaining.startsWith(":=") ||
                    remaining.startsWith("->") ||
                    remaining.startsWith("=>") ||
                    remaining.startsWith("<=") ||
                    remaining.startsWith("==") ||
                    remaining.startsWith("++") -> {
                    holder.add(
                        HighlightInfo.newHighlightInfo(com.intellij.codeInsight.daemon.impl.HighlightInfoType.INFORMATION)
                            .range(offset, offset + 2)
                            .textAttributes(DefaultLanguageHighlighterColors.OPERATION_SIGN)
                            .create()
                    )
                    offset += 2
                }
                remaining.first() in "+*=" -> {
                    holder.add(
                        HighlightInfo.newHighlightInfo(com.intellij.codeInsight.daemon.impl.HighlightInfoType.INFORMATION)
                            .range(offset, offset + 1)
                            .textAttributes(DefaultLanguageHighlighterColors.OPERATION_SIGN)
                            .create()
                    )
                    offset++
                }
                remaining.first().isLetter() -> {
                    val wordEnd = findWordEnd(text, offset + 1)
                    val word = text.substring(offset, wordEnd)
                    if (word in KEYWORDS) {
                        holder.add(
                            HighlightInfo.newHighlightInfo(com.intellij.codeInsight.daemon.impl.HighlightInfoType.INFORMATION)
                                .range(offset, wordEnd)
                                .textAttributes(DefaultLanguageHighlighterColors.KEYWORD)
                                .create()
                        )
                    }
                    offset = wordEnd
                }
                remaining.first().isDigit() -> {
                    val numEnd = findNumberEnd(text, offset)
                    holder.add(
                        HighlightInfo.newHighlightInfo(com.intellij.codeInsight.daemon.impl.HighlightInfoType.INFORMATION)
                            .range(offset, numEnd)
                            .textAttributes(DefaultLanguageHighlighterColors.NUMBER)
                            .create()
                    )
                    offset = numEnd
                }
                else -> offset++
            }
        }
    }

    override fun analyze(file: PsiFile, updateWholeFile: Boolean, holder: HighlightInfoHolder, action: Runnable): Boolean {
        if (file.language !is DoxaLanguage) return false
        this.holder = holder
        action.run()
        return true
    }

    override fun clone(): HighlightVisitor = DoxaHighlightVisitor()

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
