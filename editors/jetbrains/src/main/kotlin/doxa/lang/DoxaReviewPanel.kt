package doxa.lang

import com.intellij.openapi.actionSystem.AnAction
import com.intellij.openapi.actionSystem.AnActionEvent
import com.intellij.openapi.fileEditor.FileEditorManager
import com.intellij.openapi.project.Project
import com.intellij.openapi.wm.ToolWindow
import com.intellij.openapi.wm.ToolWindowFactory
import com.intellij.openapi.wm.ToolWindowManager
import com.intellij.ui.components.JBLabel
import com.intellij.ui.components.JBScrollPane
import com.intellij.ui.components.JBTextArea
import com.intellij.ui.content.ContentFactory
import java.awt.BorderLayout
import java.awt.FlowLayout
import java.awt.Font
import javax.swing.BorderFactory
import javax.swing.JButton
import javax.swing.JPanel

/**
 * The Doxa Review tool window.
 *
 * One text area renders the `doxa/review` result for the caret, using the
 * same fields the VS Code review panel shows (statement, hash, trust flags,
 * tactic blocks, recursion record, restsOn entries, dependencies, SCC, group,
 * outline, goals, diff). The request goes through
 * [DoxaLspConnector.sendRequestAsync], so the action never blocks the UI
 * thread.
 */
class DoxaReviewPanel(private val project: Project) : JPanel(BorderLayout()) {
    private val output = JBTextArea()
    private val status = JBLabel()
    private val connector get() = DoxaLspService.getInstance(project).connector

    init {
        output.isEditable = false
        output.lineWrap = true
        output.font = Font(Font.MONOSPACED, Font.PLAIN, output.font.size)
        output.border = BorderFactory.createEmptyBorder(8, 10, 8, 10)
        output.text = EMPTY

        val controls = JPanel(FlowLayout(FlowLayout.LEFT, 8, 4))
        val review = JButton("Review at Cursor")
        review.addActionListener { reviewAtCursor() }
        controls.add(review)
        controls.add(status)

        add(controls, BorderLayout.NORTH)
        add(JBScrollPane(output), BorderLayout.CENTER)
    }

    /** Send `doxa/review` for the selected editor and render the result. */
    fun reviewAtCursor() {
        val editor = FileEditorManager.getInstance(project).selectedTextEditor
        val uri = editor?.let { DoxaReview.uri(it) }
        if (editor == null || uri == null) {
            output.text = "Open a .doxa file to review its declarations."
            return
        }
        if (!connector.isRunning) {
            output.text = "Doxa review: the language server is not running."
            return
        }
        // The review reads the file on disk; save first so the result and the
        // `saved` flag describe the buffer the user sees.
        DoxaReview.save(editor)
        connector.ensureFileSent(uri, editor.document.text)
        val (line, character) = DoxaReview.position(editor)
        status.text = "Reviewing…"
        output.text = "Reviewing $uri…"
        connector.sendRequestAsync(
            "doxa/review",
            DoxaReview.params(uri, line, character),
            30,
        ) { result ->
            status.text = ""
            output.text = DoxaReviewText.render(result as? Map<*, *>)
        }
    }

    companion object {
        /** The tool window id the factory and the action share. */
        const val TOOL_WINDOW_ID = "Doxa Review"

        private const val EMPTY =
            "Place the cursor in a declaration and run Doxa: Review Declaration."
    }
}

/** Creates the review tool window content. */
class DoxaReviewToolWindowFactory : ToolWindowFactory {
    override fun createToolWindowContent(project: Project, toolWindow: ToolWindow) {
        val content = ContentFactory.getInstance()
            .createContent(DoxaReviewPanel(project), "", false)
        toolWindow.contentManager.addContent(content)
    }
}

/** Opens the review tool window and reviews the declaration at the caret. */
class DoxaReviewAction : AnAction() {
    override fun actionPerformed(event: AnActionEvent) {
        val project = event.project ?: return
        val toolWindow = ToolWindowManager.getInstance(project)
            .getToolWindow(DoxaReviewPanel.TOOL_WINDOW_ID) ?: return
        toolWindow.activate({
            toolWindow.contentManager.contents.firstOrNull()
                ?.component
                ?.let { it as? DoxaReviewPanel }
                ?.reviewAtCursor()
        }, true)
    }

    override fun update(event: AnActionEvent) {
        event.presentation.isEnabled = event.project != null
    }
}
