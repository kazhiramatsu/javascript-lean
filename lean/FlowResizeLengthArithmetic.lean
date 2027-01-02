import FlowLinearFetch
import FlowLinearAsk
import FlowLinearGuard
import FlowTypedGetterView
import Test262TypedRABLength

/-! Expected element counts use the same binary64 division as the
test model. Flooring a nonnegative finite result is characterized by
both bounding inequalities, including exact multiples. -/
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
open TypedRABLength (minus Divided)

def subtract (n offset : Nat) (off : Bool) : Code Unit Nat :=
  if off then require (offset ≤ n) (.done (n-offset)) else .done n

theorem subtract_eq : effect (subtract n offset off) () = (minus n offset off).map (·,()) := by
  cases off with
  | false => rfl
  | true =>
    by_cases ok : offset ≤ n
    · rw [subtract,ite_eq_left rfl,require,ite_eq_left ok]
      unfold minus
      rw [decide_eq_true ok]; rfl
    · rw [subtract,ite_eq_left rfl,require,ite_eq_right ok]
      unfold minus
      rw [decide_eq_false ok]; rfl

def division (w n : Nat) : Code Unit Values.Number :=
  fetch (quotient (.ofNat n) (.ofNat w)) .done

theorem division_iff {x : Values.Number} : Runs machine (division w n) () x () ↔
    quotient (.ofNat n) (.ofNat w) = some x := by
  rw [division,Flow.Linear.fetch_runs]
  exact ⟨fun ⟨_,eq,ran⟩ => by cases ran;exact eq,fun eq => ⟨_,eq,.done⟩⟩

def floor (w n : Nat) : Code Unit Nat :=
  (division w n).bind fun x => fetch x.finiteUnits fun pair =>
    require (pair.1 = false) (.done (pair.2 / 2^1074))

theorem floor_iff : Trace (floor w n) () k () ↔ Divided w n true k := by
  rw [Trace,Flow.VM.execution_iff,floor,Runs.bind_iff]
  constructor
  · rintro ⟨x,⟨⟩,step,parts⟩
    obtain ⟨⟨sign,u⟩,eq,rest⟩ := Flow.Linear.fetch_runs.mp parts
    obtain ⟨signOk,ran⟩ := require_iff.mp rest
    change sign = false at signOk
    cases signOk
    cases ran
    exact ⟨x,division_iff.mp step,TypedRABLength.rounded_ok (by rw [TypedRABLength.rounded,eq];rfl)⟩
  · rintro ⟨x,eq,ok⟩
    change TypedRABLength.Floor x k at ok
    obtain ⟨u,parts,lo,hi⟩ := ok
    exact ⟨x,(),division_iff.mpr eq,Flow.Linear.fetch_runs.mpr ⟨(false,u),parts,
      require_iff.mpr ⟨rfl,Runs.done_iff.mpr ⟨Nat.div_eq_of_lt_le lo hi,rfl⟩⟩⟩⟩

end JsProof.Test262.ResizeLength
