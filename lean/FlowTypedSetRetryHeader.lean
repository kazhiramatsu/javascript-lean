import Test262TypedSetRetry
import FlowIntrinsicPath

/-! Resolve both prototype members against the harness global. A
successful typeof probe must refer to the very object just read. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetRetryComposition
open TypedSetRetry
open Objects.TypedArrays (Witness Element)
open TypedArrayStates (bufferId)
open TypedSetCopy (slots load)
open Objects.DataViews (Bytes)
open GeneratorMeta (V str)
variable {p : TypedSetRetry.Program} {a b : Witness} {n : Nat} {e : Element}
  {h : Objects.Heap Bytes} {r : Reason} {resources : Bool}
open IntrinsicTypeComposition (resolve resolve_iff compare_iff)
open IntrinsicPlans (Trace Code ensure seq seq_iff trace_iff ensure_iff)
open IntrinsicType (Resolves Observed)
open Flow (Runs)
open Objects (Heap)

def check (base field : String) (id : Nat) : Code Unit Unit :=
  (resolve 0 (.member base field)).bind fun v =>
    seq (ensure (decide (v = .object id)))
      (IntrinsicTypeComposition.compare callable v .typeOf (str "function"))

theorem check_iff {base field : String} {id : Nat} {s t : Heap Unit} :
    Runs IntrinsicPlans.system (check base field id) s () t ↔
      Resolves s 0 (.member base field) (.object id) ∧
      Observed s callable .typeOf (.object id) (str "function") ∧ s = t := by
  rw [check,Runs.bind_iff]
  constructor
  · rintro ⟨v,_,got,last⟩
    obtain ⟨path,rfl⟩ := resolve_iff.mp got
    obtain ⟨_,yes,compared⟩ := seq_iff.mp last
    obtain ⟨same,rfl⟩ := ensure_iff.mp yes
    cases of_decide_eq_true same
    exact ⟨path,compare_iff.mp compared⟩
  · rintro ⟨path,measured,rfl⟩
    exact ⟨_,_,resolve_iff.mpr ⟨path,rfl⟩,seq_iff.mpr
      ⟨_,ensure_iff.mpr ⟨decide_eq_true rfl,rfl⟩,compare_iff.mpr ⟨measured,rfl⟩⟩⟩

def Ready := Trace (seq (check "TypedArray" "set" 5) (check "ArrayBuffer" "resize" 6))
  initial () initial

theorem ready_iff : Ready ↔ Header := by
  rw [Ready,trace_iff,seq_iff,Header]
  constructor
  · rintro ⟨_,first,second⟩
    obtain ⟨path,kind,rfl⟩ := check_iff.mp first
    obtain ⟨path',kind',_⟩ := check_iff.mp second
    exact ⟨header.1,path,kind,path',kind'⟩
  · rintro ⟨_,path,kind,path',kind'⟩
    exact ⟨initial,check_iff.mpr ⟨path,kind,rfl⟩,check_iff.mpr ⟨path',kind',rfl⟩⟩

end JsProof.Test262.TypedSetRetryComposition
