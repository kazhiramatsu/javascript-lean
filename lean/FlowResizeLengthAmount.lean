import FlowResizeLengthArithmetic

/-! Plain division checks the exact floating result before using
the natural quotient. A saved count comes only from the selected
body and is multiplied by the byte width when requested. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ResizeLength
open TypedRABLength (Shape View Check Body Amount Round Example)
open Objects.TypedArrays (Element)
open TypedArrayBrands (number)
open TypedArrayStates (Layout targetId bufferId)
open TypedArrayFamily (projection Visits visits_iff)
open Flow.Linear (Code machine effect require require_iff fetch ask ask_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {s : Shape} {v : View} {n w k offset maximum : Nat}
  {saved : Option Nat} {a : Amount} {off enabled : Bool} {body : Body}
  {q : Check} {xs : List Check} {rs : List Round}
open Compound.ArithmeticNumber (quotient)
open TypedRABLength (divide Divided)

def exactCount (w n : Nat) : Code Unit Nat :=
  (division w n).bind fun x => require (x = .ofNat (n/w)) (.done (n/w))

theorem exact_iff :
    Trace (exactCount w n) () (n/w) () ↔ Divided w n false (n/w) := by
  rw [Trace,Flow.VM.execution_iff,exactCount,Runs.bind_iff]
  exact ⟨fun ⟨x,⟨⟩,q,rest⟩ => ⟨x,division_iff.mp q,(require_iff.mp rest).1⟩,
    fun ⟨x,q,eq⟩ => ⟨x,(),division_iff.mpr q,require_iff.mpr ⟨eq,.done⟩⟩⟩

theorem exact_eq (w n : Nat) : effect (exactCount w n) () = (divide w n false).map (·,()) := by
  rw [exactCount,Flow.Linear.sequence,division,Flow.Linear.lookup,divide]
  cases quotient (.ofNat n) (.ofNat w) with
  | none => rfl
  | some x =>
    change effect (require (x = .ofNat (n/w)) (.done (n/w))) () =
      (((guard (decide (x = .ofNat (n/w))) : Option Unit) >>= fun _ => some (n/w)).map (·,()))
    by_cases h : x = .ofNat (n/w)
    · rw [require,ite_eq_left h]
      rw [decide_eq_true h]; rfl
    · rw [require,ite_eq_right h]
      rw [decide_eq_false h]; rfl

def amount (w offset : Nat) (saved : Option Nat) : Amount → Code Unit Nat
  | .plain x => .done x
  | .scaled x => .done (x*w)
  | .offset => .done offset
  | .difference x => subtract x offset true
  | .divided x off => (subtract x offset off).bind (exactCount w)
  | .saved times => fetch saved fun x => .done (if times then x*w else x)

theorem amount_eq : effect (amount w offset saved a) () = (a.eval w offset saved).map (·,()) := by
  cases a with
  | plain | scaled | offset => rfl
  | saved => cases saved <;> rfl
  | difference => exact subtract_eq
  | divided x flag =>
    rw [amount,Flow.Linear.sequence,subtract_eq,Amount.eval]
    cases TypedRABLength.minus x offset flag with
    | none => rfl
    | some input => exact exact_eq _ _

theorem amount_iff :
    Trace (amount w offset saved a) () k () ↔ a.eval w offset saved = some k := by
  rw [Trace,Flow.Linear.trace_iff,amount_eq]
  cases a.eval w offset saved with
  | none => exact ⟨fun h => (nomatch h),fun h => (nomatch h)⟩
  | some x =>
    exact ⟨fun h => congrArg some (Prod.mk.inj (Option.some.inj h)).1,
      fun h => by cases h;rfl⟩

end JsProof.Test262.ResizeLength
