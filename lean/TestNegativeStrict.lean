import TestNegative

/-!
Strict variants need no second full-file scan for a sloppy-mode violation.
The tiny synthetic directive is proved to be a complete token prefix.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative

theorem bytes_directive (s : String) :
    bytes ("\"use strict\";\n" ++ s) = bytes "\"use strict\";\n" ++ bytes s := by rfl

theorem Lexed.strict {cs ts} (h : Lexed cs ts) :
    Lexed (bytes "\"use strict\";\n" ++ cs) (.directive :: .semi :: .barrier :: ts) := by
  let tail := skip 'u' (skip 's' (skip 'e' (skip ' ' (skip 's' (skip 't' (skip 'r'
    (skip 'i' (skip 'c' (skip 't' (skip '"' (here (';' :: '\n' :: cs))))))))))))
  exact .emit (tail := tail) (by rfl)
    (.emit (tail := here ('\n' :: cs)) (by rfl) (.emit (tail := here cs) (by rfl) h))

theorem isolate_strict (ts : List Token) :
    isolate true (.directive :: .semi :: .barrier :: ts) = isolate false ts := by rfl

theorem Isolated.strict {text shape} (raw : Isolated false text shape) :
    Isolated true text shape := by
  obtain ⟨small, ts, lhs, scan, frame, spelling⟩ := raw
  change ascii (bytes text) = true at small
  change Lexed (bytes text) ts at scan
  unfold Isolated
  rw [show effective true text = "\"use strict\";\n" ++ text from rfl, bytes_directive]
  refine ⟨?_, .directive :: .semi :: .barrier :: ts, lhs, scan.strict, ?_, spelling⟩
  · exact small
  · exact (isolate_strict ts).trans frame

theorem Permitted.sloppy {shape} (h : Permitted true shape) : Permitted false shape := by
  cases h with
  | chain trace => exact .chain trace
  | power => exact .power
  | @assignment target simple =>
    apply Permitted.assignment
    cases target <;> first | rfl | cases simple

theorem SyntaxError.strict {text} (raw : SyntaxError false text) : SyntaxError true text := by
  obtain ⟨shape, iso, bad⟩ := raw
  exact ⟨shape, iso.strict, fun h => bad h.sloppy⟩

theorem both {text reason} (h : check false text = some reason) :
    SyntaxError false text ∧ SyntaxError true text := by
  have raw := sound h
  exact ⟨raw, raw.strict⟩

end JsProof.Test262.Negative
