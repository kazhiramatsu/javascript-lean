import JSiteReachControl

/-!
Filtering keeps the first matching occurrence in its original position
relative to other retained rows. The byte-length remainder only narrows
the list to scan. A collision still requires full string equality.
-/
namespace JsProof.JSCert.Typed.Reach
open Concrete Total
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

abbrev Row := String × Nat × Bool

def bucket (key : String) := key.utf8ByteSize % 19
def narrowed (n : Nat) : List Row := outPositions.filter (fun row => bucket row.1 == n)

theorem sameLookup (key : String) (rows : List Row) :
    (rows.filter (fun row => bucket row.1 == bucket key)).find? (fun row => row.1 == key) =
    rows.find? (fun row => row.1 == key) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    by_cases hit : row.1 = key
    · simp [hit]
    · simp only [List.filter_cons]
      split <;> simp [hit,ih]

theorem indexed {key : String} {plan : Position} {kids : List Nat}
    {n : Nat} {rows : List Row} (eq : narrowed n = rows)
    (h : bucket key = n ∧ rows.find? (fun row => row.1 == key) = plan ∧
      embedded key = kids ∧ key ≠ deletion) :
    Index key plan kids := by
  refine ⟨?_,h.2.2⟩
  unfold OutSelection.plan
  rw [← sameLookup]
  change (narrowed (bucket key)).find? _ = _
  rw [h.1,eq,h.2.1]

end JsProof.JSCert.Typed.Reach
