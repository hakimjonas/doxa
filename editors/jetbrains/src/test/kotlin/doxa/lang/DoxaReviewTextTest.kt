package doxa.lang

import com.google.gson.Gson
import org.junit.Assert.assertEquals
import org.junit.Assert.assertFalse
import org.junit.Assert.assertTrue
import org.junit.Test

/**
 * Rendering of the `doxa/review` result.
 *
 * The fixture is the shape the language server returns: `review` (file,
 * fragment, export count, declarations with statement, trust, dependencies,
 * SCC, group and outline), `saved`, and `proofState` with goal contexts.
 */
class DoxaReviewTextTest {

    private fun parse(json: String): Map<*, *> =
        Gson().fromJson(json, Map::class.java)

    private val reviewFixture = """
        {
          "review": {
            "file": "/tmp/review_probe.doxa",
            "fragment": "review_probe-v1",
            "export": {"declarations": 2},
            "declarations": [
              {
                "id": "review_probe/id",
                "kind": "val",
                "statement": {
                  "type": "(_a: Type) -> _a -> _a",
                  "hash": "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
                },
                "dependencies": ["review_probe/Nat", "prelude/Eq"],
                "scc": ["review_probe/id"],
                "group": "review_probe/id",
                "trust": {
                  "opaque": false,
                  "quotient": false,
                  "sprop": false,
                  "tacticBlockHeadline": true
                },
                "tacticBlocks": [
                  {"kind": "headline", "span": {"start": 36, "end": 60}}
                ],
                "recursion": {
                  "form": "struct",
                  "argument": "n",
                  "explicit": false,
                  "group": "review_probe/group/id",
                  "decreasingArg": 0,
                  "arity": 1
                },
                "restsOn": [
                  {"id": "review_probe/helper", "kinds": ["tacticBlock", "decreasingBy"]}
                ],
                "outline": {
                  "source": "source",
                  "steps": [
                    {"kind": "intro", "name": "A", "type": null, "proof": "term"},
                    {"kind": "exact", "name": "x", "type": null, "proof": "term"}
                  ]
                }
              },
              {
                "id": "review_probe/subMeasure",
                "kind": "fun",
                "statement": {
                  "type": "(m: Nat) -> Nat",
                  "hash": "fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210"
                },
                "dependencies": ["review_probe/Nat"],
                "scc": null,
                "group": null,
                "trust": {
                  "opaque": false,
                  "quotient": false,
                  "sprop": false,
                  "tacticBlockHeadline": false
                },
                "tacticBlocks": [
                  {"kind": "decreasing_by", "span": {"start": 10, "end": 20}}
                ],
                "recursion": {
                  "form": "decreases",
                  "argument": null,
                  "explicit": null,
                  "measure": "sub m (succ zero)",
                  "decreasingBy": {"start": 10, "end": 20},
                  "encoding": "acc-rect",
                  "nestedMeasuredMatch": true,
                  "group": null,
                  "decreasingArg": null,
                  "arity": null
                },
                "restsOn": [],
                "outline": {"source": "none", "steps": []}
              }
            ],
            "diff": {"status": "present"}
          },
          "selected": {"name": "id", "kind": "val"},
          "saved": true,
          "proofState": [
            {
              "span": {"start": {"line": 4, "character": 4}, "end": {"line": 4, "character": 9}},
              "solved": false,
              "goals": [
                {
                  "context": [
                    {"name": "A", "type": "Type"},
                    {"name": "x", "type": "A"}
                  ],
                  "target": "A"
                }
              ]
            }
          ]
        }
    """.trimIndent()

    @Test
    fun rendersTheReviewFields() {
        val text = DoxaReviewText.render(parse(reviewFixture))

        assertTrue(text, text.contains("doxa review: /tmp/review_probe.doxa"))
        assertTrue(text, text.contains("fragment review_probe-v1 · 2 declarations"))
        assertTrue(text, text.contains("Declaration review_probe/id"))
        assertTrue(text, text.contains("statement: (_a: Type) -> _a -> _a"))
        assertTrue(
            text,
            text.contains(
                "hash: 0123456789abcdef0123456789abcdef" +
                    "0123456789abcdef0123456789abcdef",
            ),
        )
        assertTrue(
            text,
            text.contains(
                "trust: opaque no · quotient no · sprop no · " +
                    "tacticBlockHeadline yes",
            ),
        )
        assertTrue(text, text.contains("tactic blocks: headline 36..60"))
        assertTrue(text, text.contains("recursion: struct n, default, group review_probe/group/id, decreasingArg 0, arity 1"))
        assertTrue(text, text.contains("restsOn: review_probe/helper (tacticBlock, decreasingBy)"))
        assertTrue(
            text,
            text.contains(
                "recursion: decreases, measure sub m (succ zero), " +
                    "decreasing_by 10..20, encoding acc-rect, nested measured match",
            ),
        )
        assertTrue(text, text.contains("dependencies: review_probe/Nat, prelude/Eq"))
        assertTrue(text, text.contains("scc: review_probe/id"))
        assertTrue(text, text.contains("group: review_probe/id"))
        assertTrue(text, text.contains("- intro A"))
        assertTrue(text, text.contains("- exact x"))
        assertTrue(text, text.contains("⊢ A"))
        assertTrue(text, text.contains("diff: present"))
        assertFalse("a saved buffer gets no warning", text.contains("unsaved"))
    }

    @Test
    fun warnsAboutAnUnsavedBuffer() {
        val result = parse(
            """
            {
              "review": {"file": "/tmp/x.doxa", "fragment": "x", "export": {"declarations": 0},
                         "declarations": [], "diff": {"status": "skipped"}},
              "saved": false,
              "proofState": []
            }
            """.trimIndent(),
        )
        val text = DoxaReviewText.render(result)
        assertTrue(text, text.contains("unsaved changes"))
        assertTrue(text, text.contains("No goals at the cursor."))
        assertFalse("a skipped diff is not shown", text.contains("diff:"))
    }

    @Test
    fun rendersNoGoalsForASolvedBlock() {
        val result = parse(
            """
            {
              "review": {"file": "/tmp/x.doxa", "fragment": "x", "export": {"declarations": 0},
                         "declarations": [], "diff": {"status": "skipped"}},
              "saved": true,
              "proofState": [{"solved": true, "goals": []}]
            }
            """.trimIndent(),
        )
        assertTrue(DoxaReviewText.render(result).contains("No goals."))
    }

    @Test
    fun rendersTheEmptyStateWithoutAResult() {
        assertEquals(DoxaReviewText.NO_RESPONSE, DoxaReviewText.render(null))
        assertEquals(DoxaReviewText.NO_RESULT, DoxaReviewText.render(emptyMap<Any?, Any?>()))
    }
}
