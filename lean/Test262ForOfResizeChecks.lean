import Test262ForOfResizeRun

/-!
The check enumerates the finite set of element kinds. A successful
check is equivalent to an operational guarantee for every kind.
No executable test oracle supplies the outcome.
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

def checkAt (p : Scenario) (e : Element) : Bool :=
  match evaluate p e with
  | none => false
  | some r => accepted p r

def Confirmed (p : Scenario) (e : Element) : Prop :=
  valid p e = true ∧ ∃ r n, Measured p e r n

theorem accepted_of_finished {p e r} (h : Finished p e r) : accepted p r = true := by
  rw [accepted,Bool.and_eq_true]
  refine ⟨decide_eq_true h.1,?_⟩
  rcases h.2 with ⟨xs,_,_,expected,equal,why,_⟩ | ⟨expected,hit,why,_⟩
  · rw [expected,why]
    exact decide_eq_true equal
  · rw [expected,why]
    exact hit

theorem checkAt_iff (p e) : checkAt p e = true ↔ Confirmed p e := by
  constructor
  · intro yes
    rw [checkAt] at yes
    cases ran : evaluate p e with
    | none => rw [ran] at yes; cases yes
    | some r =>
      rw [ran] at yes
      refine ⟨?_,r,measured ran yes⟩
      rw [evaluate] at ran
      cases ok : valid p e with
      | false => rw [ok] at ran; cases ran
      | true => rfl
  · rintro ⟨allowed,r,_,_,steps,execution,done,_⟩
    rw [checkAt,evaluate,ite_eq_left allowed,execution.replay steps]
    exact accepted_of_finished done

def kinds : List Element :=
  [.uint8,.int8,.uint16,.int16,.uint32,.int32,.float32,.float64,.clamped,
   .float16,.bigUint64,.bigInt64]

theorem complete (e : Element) : e ∈ kinds := by cases e <;> decide

abbrev Program := List Scenario

def check (ps : Program) : Bool :=
  !ps.isEmpty && ps.all (fun p => kinds.all (checkAt p))

def Verified (ps : Program) : Prop :=
  ps ≠ [] ∧ ∀ p ∈ ps, ∀ e, Confirmed p e

theorem check_iff (ps : Program) : check ps = true ↔ Verified ps := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨nonempty,ok⟩
    refine ⟨?_,?_⟩
    · intro empty; rw [empty] at nonempty; cases nonempty
    intro p hp e
    exact (checkAt_iff ..).mp ((Values.checked_all ..).mp
      ((Values.checked_all ..).mp ok p hp) e (complete e))
  · rintro ⟨nonempty,ok⟩
    refine ⟨?_,(Values.checked_all ..).mpr fun p hp => (Values.checked_all ..).mpr
      fun e _ => (checkAt_iff ..).mpr (ok p hp e)⟩
    cases ps with
    | nil => exact False.elim (nonempty rfl)
    | cons => rfl

end JsProof.Test262.ForOf.Resize
