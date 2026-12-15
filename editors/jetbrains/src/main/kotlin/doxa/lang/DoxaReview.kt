package doxa.lang

import com.intellij.openapi.editor.Editor
import com.intellij.openapi.fileEditor.FileDocumentManager

/**
 * The `doxa/review` client.
 *
 * The request shape is the one the language server serves: a `file:` URI and
 * an optional 0-based position. The review reads the file on disk, so the
 * caller saves the document first; the result's `saved` flag reports a buffer
 * that still differs from the file. No server field is added here.
 */
object DoxaReview {
    /** The review parameters for [uri] at [line]:[character]. */
    fun params(uri: String, line: Int, character: Int): Map<String, Any?> =
        mapOf(
            "uri" to uri,
            "position" to mapOf("line" to line, "character" to character),
        )

    /** The caret as a 0-based line and character. */
    fun position(editor: Editor): Pair<Int, Int> {
        val document = editor.document
        val offset = editor.caretModel.offset
        val line = document.getLineNumber(offset)
        return line to (offset - document.getLineStartOffset(line))
    }

    /** Save [editor]'s document so the review reads the current buffer. */
    fun save(editor: Editor) {
        val document = editor.document
        if (document.isWritable) {
            FileDocumentManager.getInstance().saveDocument(document)
        }
    }

    /** The file URI for a `.doxa` editor, or null for another language. */
    fun uri(editor: Editor): String? {
        val file = FileDocumentManager.getInstance().getFile(editor.document)
            ?: return null
        return if (file.extension == "doxa") file.url else null
    }
}

/**
 * A plain-text render of a `doxa/review` result.
 *
 * The fields are the ones the VS Code review panel shows: the file and
 * fragment, the declaration count, the unsaved-buffer warning, each
 * declaration's statement and hash, its trust flags, tactic blocks, recursion
 * form and measure, transitive restsOn entries, dependencies, SCC, group, and
 * outline steps, the goals at the cursor, and the diff status.
 */
object DoxaReviewText {
    /** The empty state: no review result to show. */
    const val NO_RESULT: String =
        "No review data. Place the cursor in a declaration and run " +
            "Doxa: Review Declaration."

    /** The empty state for a request that did not reach the server. */
    const val NO_RESPONSE: String =
        "Doxa review failed: no response from the language server."

    /** Render [result], the `result` member of the `doxa/review` response. */
    fun render(result: Map<*, *>?): String {
        if (result == null) return NO_RESPONSE
        val review = asObject(result["review"]) ?: return NO_RESULT
        val out = StringBuilder()

        val export = asObject(review["export"])
        val declarations = asNumber(export?.get("declarations"))
        out.append("doxa review: ").append(text(review["file"]) ?: "?").append('\n')
        out.append("fragment ").append(text(review["fragment"]) ?: "?")
            .append(" · ")
            .append(declarations?.toString() ?: "?")
            .append(" declarations")
            .append('\n')
        if (result["saved"] == false) {
            out.append(
                "warning: the document has unsaved changes. This review is " +
                    "for the saved file; save and run the action again to " +
                    "match the buffer.",
            ).append('\n')
        }

        for (entry in asList(review["declarations"])) {
            val declaration = asObject(entry) ?: continue
            out.append('\n')
            out.append("Declaration ")
                .append(text(declaration["id"]) ?: text(declaration["kind"]) ?: "declaration")
                .append('\n')
            out.append("  kind: ").append(text(declaration["kind"]) ?: "unknown").append('\n')
            val statement = asObject(declaration["statement"])
            out.append("  statement: ")
                .append(text(statement?.get("type")) ?: "unknown")
                .append('\n')
            val hash = text(statement?.get("hash"))
            if (hash != null) out.append("  hash: ").append(hash).append('\n')
            val trust = asObject(declaration["trust"])
            out.append("  trust: ")
                .append(trustFlags(trust))
                .append('\n')
            out.append("  tactic blocks: ")
                .append(formatTacticBlocks(asList(declaration["tacticBlocks"])))
                .append('\n')
            out.append("  recursion: ")
                .append(formatRecursion(asObject(declaration["recursion"])))
                .append('\n')
            out.append("  restsOn: ")
                .append(formatRestsOn(asList(declaration["restsOn"])))
                .append('\n')
            out.append("  dependencies: ")
                .append(joinText(asList(declaration["dependencies"])))
                .append('\n')
            val scc = asList(declaration["scc"])
            if (scc.isNotEmpty()) {
                out.append("  scc: ").append(joinText(scc)).append('\n')
            }
            val group = text(declaration["group"])
            if (group != null) out.append("  group: ").append(group).append('\n')
            val outline = asObject(declaration["outline"])
            val steps = asList(outline?.get("steps"))
            if (steps.isEmpty()) {
                out.append("  outline: none").append('\n')
            } else {
                out.append("  outline:").append('\n')
                for (step in steps) {
                    val s = asObject(step) ?: continue
                    out.append("    - ").append(text(s["kind"]) ?: "step")
                        .append(' ').append(text(s["name"]) ?: "")
                    val type = text(s["type"])
                    if (type != null) out.append(": ").append(type)
                    val proof = text(s["proof"])
                    if (proof != null && proof != "term") {
                        out.append(" (").append(proof).append(')')
                    }
                    out.append('\n')
                }
            }
        }

        appendGoals(out, asList(result["proofState"]))

        val diff = asObject(review["diff"])
        val status = text(diff?.get("status"))
        if (status != null && status != "skipped") {
            out.append("diff: ").append(status).append('\n')
        }
        return out.toString().trimEnd()
    }

    private fun appendGoals(out: StringBuilder, blocks: List<*>) {
        if (blocks.isEmpty()) {
            out.append('\n').append("No goals at the cursor.").append('\n')
            return
        }
        out.append('\n').append("Goals:").append('\n')
        for (entry in blocks) {
            val block = asObject(entry) ?: continue
            val goals = asList(block["goals"])
            if (block["solved"] == true || goals.isEmpty()) {
                out.append("  No goals.").append('\n')
                continue
            }
            val numbered = goals.size > 1
            for ((index, goal) in goals.withIndex()) {
                val g = asObject(goal) ?: continue
                if (numbered) out.append("  goal ").append(index + 1).append('\n')
                for (binderEntry in asList(g["context"])) {
                    val binder = asObject(binderEntry) ?: continue
                    out.append("    ").append(text(binder["name"]) ?: "")
                        .append(" : ").append(text(binder["type"]) ?: "")
                        .append('\n')
                }
                out.append("  ⊢ ").append(text(g["target"]) ?: "").append('\n')
            }
        }
    }

    private fun trustFlags(trust: Map<*, *>?): String {
        val flags = listOf("opaque", "quotient", "sprop", "tacticBlockHeadline")
        if (trust == null) return flags.joinToString(" · ") { "$it no" }
        return flags.joinToString(" · ") { "$it ${if (trust[it] == true) "yes" else "no"}" }
    }

    private fun formatTacticBlock(block: Map<*, *>): String {
        val kind = text(block["kind"]) ?: "unknown"
        val span = asObject(block["span"]) ?: return kind
        return "$kind ${numberText(span["start"])}..${numberText(span["end"])}"
    }

    private fun formatTacticBlocks(blocks: List<*>): String {
        val rendered = blocks.mapNotNull { asObject(it)?.let(::formatTacticBlock) }
        return if (rendered.isEmpty()) "none" else rendered.joinToString(", ")
    }

    private fun formatRecursion(record: Map<*, *>?): String {
        if (record == null) return "none"
        val parts = mutableListOf<String>()
        when (text(record["form"])) {
            "struct" -> {
                parts.add("struct ${text(record["argument"]) ?: "?"}")
                parts.add(if (record["explicit"] == true) "explicit" else "default")
            }
            "decreases" -> {
                parts.add("decreases")
                text(record["measure"])?.let { parts.add("measure $it") }
                asObject(record["decreasingBy"])?.let {
                    parts.add(
                        "decreasing_by ${numberText(it["start"])}..${numberText(it["end"])}",
                    )
                }
                text(record["encoding"])?.let { parts.add("encoding $it") }
                if (record["nestedMeasuredMatch"] == true) {
                    parts.add("nested measured match")
                }
            }
            else -> parts.add(text(record["form"]) ?: "unknown")
        }
        text(record["group"])?.let { group ->
            parts.add("group $group")
            asNumber(record["decreasingArg"])?.let { parts.add("decreasingArg $it") }
            asNumber(record["arity"])?.let { parts.add("arity $it") }
        }
        return parts.joinToString(", ")
    }

    private fun formatRestsOn(entries: List<*>): String {
        val rendered = entries.mapNotNull { entry ->
            val obj = asObject(entry) ?: return@mapNotNull null
            val id = text(obj["id"]) ?: "?"
            val kinds = asList(obj["kinds"]).mapNotNull { text(it) }
            val kindText = if (kinds.isEmpty()) "?" else kinds.joinToString(", ")
            "$id ($kindText)"
        }
        return if (rendered.isEmpty()) "none" else rendered.joinToString(", ")
    }

    private fun numberText(value: Any?): String = asNumber(value)?.toString() ?: "?"

    private fun joinText(values: List<*>): String {
        val rendered = values.mapNotNull { text(it) }
        return if (rendered.isEmpty()) "none" else rendered.joinToString(", ")
    }

    private fun asObject(value: Any?): Map<*, *>? = value as? Map<*, *>

    private fun asList(value: Any?): List<*> = value as? List<*> ?: emptyList<Any?>()

    private fun asNumber(value: Any?): Int? = (value as? Number)?.toInt()

    private fun text(value: Any?): String? = value as? String
}
