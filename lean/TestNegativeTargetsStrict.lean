import TestNegativeTargets

/-!
Strict variants need no second full-file scan for a sloppy-mode violation.
The tiny synthetic directive is proved to be a complete token prefix.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.Targets

theorem bytes_directive (s : String) :
    bytes ("\"use strict\";\n" ++ s) = bytes "\"use strict\";\n" ++ bytes s := by rfl

theorem Scanned.strict {cs ts} (h : Scanned cs ts) :
    Scanned (bytes "\"use strict\";\n" ++ cs) (.directive :: .semi :: .barrier :: ts) := by
  let tail := skip 'u' (skip 's' (skip 'e' (skip ' ' (skip 's' (skip 't' (skip 'r'
    (skip 'i' (skip 'c' (skip 't' (skip '"' (here (';' :: '\n' :: cs))))))))))))
  exact .emit (tail := tail) (by rfl)
    (.emit (tail := here ('\n' :: cs)) (by rfl) (.emit (tail := here cs) (by rfl) h))

theorem subject_strict (ts : List T) :
    subject true (.directive :: .semi :: .barrier :: ts) = subject false ts := by rfl

theorem Isolated.strict {text use target} (raw : Isolated false text use target) :
    Isolated true text use target := by
  obtain ⟨small, ts, lhs, scan, frame, spelling⟩ := raw
  change ascii (bytes text) = true at small
  change Scanned (bytes text) ts at scan
  unfold Isolated
  rw [show effective true text = "\"use strict\";\n" ++ text from rfl, bytes_directive]
  refine ⟨?_, .directive :: .semi :: .barrier :: ts, lhs, scan.strict, ?_, spelling⟩
  · exact small
  · exact (subject_strict ts).trans frame

theorem Permitted.sloppy {use target} (h : Permitted true use target) :
    Permitted false use target := by
  induction h with
  | identifier => exact .identifier
  | restricted => exact .restricted rfl
  | property => exact .property
  | legacy e => exact .legacy e
  | grouped _ ih => exact .grouped ih

theorem SyntaxError.strict {text} (raw : SyntaxError false text) : SyntaxError true text := by
  obtain ⟨use, target, iso, bad⟩ := raw
  exact ⟨use, target, iso.strict, fun h => bad h.sloppy⟩

theorem both {text reason} (h : check false text = some reason) :
    SyntaxError false text ∧ SyntaxError true text := by
  have raw := sound h
  exact ⟨raw, raw.strict⟩

end JsProof.Test262.Negative.Targets
