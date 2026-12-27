import Test262ForOfResizeRead

/-!
Preserve source order and the buffer sharing discipline. The
common seed of a mutating-only program is a proof witness for the
read-only branch, never an additional observable allocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Resize
open JsProof.Objects.DataViews (Bytes)
open JsProof.Objects.TypedArrays (Element Fixed SetRead Witness View)
open JsProof.Objects.Resizable (Block)
open TypedArrayResize (format)

/-- The last three constructors are the harness's empty subclasses.
Their effective element kinds agree with their canonical superclasses.
The caller must check the constructor roster in its fresh realm. -/
def constructors (float16 : Bool) : List Element :=
  [.uint8,.int8,.uint16,.int16,.uint32,.int32,.float32,.float64,.clamped] ++
  (if float16 then [.float16] else []) ++ [.bigUint64,.bigInt64,.uint8,.float32,.bigInt64]

theorem roster_length (float16 : Bool) :
    (constructors float16).length = if float16 then 15 else 14 := by
  cases float16 <;> rfl

/-- The per-block identifiers are local. Each mutating test gets
another fresh block. Non-mutating tests all observe the same seed. -/
inductive Calls (e : Element) (little : Bool) (shared : Block) : Program → Prop
  | nil : Calls e little shared []
  | plain : p.request = none → Measured p e r n →
      Visits p e little n (start e) shared r.state shared →
      Calls e little shared rest → Calls e little shared (p :: rest)
  | fresh : p.request = some req → Seed e little 10 Objects.DataViews.zeros h →
      Measured p e r n → Visits p e little n (start e) (initial e h) r.state b →
      Objects.Resizable.Resize 0 (initial e h) (p.after e) true (true,b) →
      Calls e little shared rest → Calls e little shared (p :: rest)

theorem calls {ps : Program} {e : Element} {little : Bool} {h}
    (verified : ∀ p ∈ ps, Confirmed p e)
    (seed : Seed e little 10 Objects.DataViews.zeros h) :
    Calls e little (initial e h) ps := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    have rest := ih (fun x hx => verified x (.tail _ hx))
    obtain ⟨_,r,n,yes⟩ := verified p (.head _)
    cases kind : p.request with
    | none =>
      obtain ⟨_,visits,_⟩ := yes.2.2.2.2.2.2 _ _ _ seed
      rw [visits.shared kind] at visits
      exact .plain kind yes visits rest
    | some req =>
      obtain ⟨k,writes⟩ := fill e little (n := 10) (Nat.le_refl _) Objects.DataViews.zeros
      obtain ⟨_,visits,_,effect⟩ := yes.2.2.2.2.2.2 _ _ _ writes
      rw [kind] at effect
      exact .fresh kind writes yes visits effect rest

inductive Family (ps : Program) (little : Bool) : List Element → Prop
  | nil : Family ps little []
  | next : Seed e little 10 Objects.DataViews.zeros h → Calls e little (initial e h) ps →
      Family ps little es → Family ps little (e :: es)

theorem all_kinds {ps : Program} (ok : Verified ps) (little : Bool) (es : List Element) :
    Family ps little es := by
  induction es with
  | nil => exact .nil
  | cons e es ih =>
    obtain ⟨_,seed⟩ := fill e little (n := 10) (Nat.le_refl _) Objects.DataViews.zeros
    exact .next seed (calls (fun p hp => ok.2 p hp e) seed) ih

end JsProof.Test262.ForOf.Resize
