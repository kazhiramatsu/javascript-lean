import FlowArrayHasLoop
import FlowTypedFromTruncateLength
import FlowTypedArrayMember

/-! Coercing fromIndex can clear the array after length has already
been captured. Preserve the real setter, its write, and the separate
normal or abrupt report in both modes. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHasComposition
open ArrayHas
open GeneratorMeta (V flag num key)
open IteratorCells.Id (source arrayCtor arrayProto)
open Objects (Heap ObjectId Key)
open Objects.Assign (lengthKey indexKey)
open Objects.Iteration
open Flow.Linear (Code effect machine require fetch)
variable {p : ArrayHas.Program} {h t : Memory} {k : Key}
open Objects.Arrays
open Flow.ArrayLengthWrite (set set_iff set_effect)
open Flow.Linear (sequence effect_of_implements)

abbrev setter := Flow.Coercion.methods (Q:=Empty) (R:=Empty) sizeOps.numbers.conversion

def shrink := set setter sizeOps source (num 0)

def Shrinks (strict : Bool) (h t : Memory) : Prop :=
  ∃ status, Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start shrink h)
    (Flow.VM.start (.done status) t) ∧
    SetLength.Request.report source (.assign strict (num 0)) (status,t) = (.normal (num 0),t)

theorem shrinks_iff {strict : Bool} :
    Shrinks strict h t ↔
      SetLength.Invoked sizeOps source (.assign strict (num 0)) h (.normal (num 0),t) := by
  constructor
  · rintro ⟨status,tr,report⟩
    exact ⟨(status,t),(set_iff (ops:=sizeOps) (Flow.Coercion.models machine _)).mp tr,report⟩
  · rintro ⟨⟨status,u⟩,ran,report⟩
    have eq : u = t := by
      have same := congrArg Prod.snd report
      cases status with
      | normal v => cases strict <;> cases v <;> exact same
      | _ => cases strict <;> exact same
    cases eq
    exact ⟨status,(set_iff (ops:=sizeOps) (Flow.Coercion.models machine _)).mpr ran,report⟩

def valueOf (p : ArrayHas.Program) (fn self : V) (args : List V) :
    Code Memory (Objects.Completion V) :=
  require (fn = .object offsetFn ∧ self = .object offsetId ∧ args = []) <|
    shrink.bind fun
      | .normal true => .done (.normal (.primitive (.number p.offset)))
      | _ => .blocked "setter did not succeed"

theorem value_effect (p : ArrayHas.Program) (fn self : V) (args : List V) (s : Memory) :
    effect (valueOf p fn self args) s = (conversions p).call s fn self args := by
  rw [valueOf,require,conversions]
  dsimp only
  split
  · rw [sequence,shrink,set_effect (ops:=sizeOps) (Flow.Coercion.models machine _),clear]
    cases SetLength.set sizeOps source (num 0) s with
    | none => rfl
    | some pair =>
      obtain ⟨status,u⟩ := pair
      cases status with
      | normal v => cases v <;> rfl
      | _ => rfl
  · rfl

def coercion (p : ArrayHas.Program) : Flow.Coercion.Methods Events Empty Empty where
  get i k := .read fun s => TypedIntrinsic.read ArraySize.inert i k s.nodes.length
  callable := (conversions p).callable
  call := valueOf p

theorem coercion_models (p : ArrayHas.Program) :
    Flow.Coercion.Models machine (coercion p) (numbers p).conversion := by
  refine ⟨?_,fun _ _ => rfl,?_⟩
  · intro i k s out u
    exact Flow.Runs.read_iff.trans
      (Flow.OrdinaryAccess.get_iff (TypedIntrinsic.dispatches ArraySize.inert) i k
        (.object i) s.nodes.length)
  · intro fn self args s out u
    rw [Flow.Linear.runs_iff,coercion,value_effect]
    rfl

end JsProof.Test262.ArrayHasComposition
