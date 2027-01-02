import FlowResizeLengthAmount

/-! Both explicitly fixed and tracking views use the region constructor
and its original offset, count and live byte size. Probe each width on
the constructor and on its instance prototype. -/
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
open TypedRegionComposition (construct construct_iff)
open TypedRABLength (InstanceWidth Created Allocated)
open TypedArrayFamily (address)
open GeneratorMeta (key)
open TypedGetterComposition (Metadata width_iff)
variable {fixed : Bool} {id : Nat}
  {out : Except Objects.TypedArrays.Region.Fault Objects.TypedArrays.Witness}

def args (s : Shape) : TypedRegionComposition.Steps Unit :=
  ⟨.done (.ok s.offset),s.fixed.map fun k => .done (.ok k)⟩

theorem convert (s : Shape) (e : Element) (n : Nat) (fixed : Bool) (id : Nat) :
    TypedRegionComposition.Implements (args s) (s.input e n fixed id) := by
  refine ⟨fun _ => rfl,?_⟩
  unfold args Shape.input
  dsimp only
  cases s.fixed with
  | none => exact True.intro
  | some k => exact fun _ => rfl

def build (s : Shape) (e : Element) (n : Nat) (fixed : Bool) (id receiver : Nat) :=
  construct (s.input e n fixed id) receiver (args s)

theorem build_iff {receiver : Nat} :
    Trace (build s e n fixed id receiver) () out () ↔
      Objects.TypedArrays.Region.Constructed (s.input e n fixed id) receiver () (out,()) :=
  construct_iff (convert s e n fixed id)

def Built (s : Shape) (e : Element) (n : Nat) :=
  Trace (build s e n false bufferId targetId) () (.ok ((s.layout e).record (.live n))) ()

theorem built_iff : Built s e n ↔ Created s e n := build_iff

def Width (e : Element) :=
  let h := projection e .prototype (.named "BYTES_PER_ELEMENT")
  ∀ fn : Objects.Calls Unit,
    Trace (Flow.OrdinaryAccess.get (TypedIntrinsic.dispatch fn) (address .prototype e)
      (key "BYTES_PER_ELEMENT") TypedArrayStates.target 1) h (.normal (number e.bytes)) h

theorem width_get : Width e ↔ InstanceWidth e := by
  apply forall_congr'
  intro fn
  rw [Trace,Flow.VM.execution_iff,Flow.OrdinaryAccess.get_iff (TypedIntrinsic.dispatches fn),
    Objects.get_iff]

def Started (v : View) (n : Nat) (e : Element) :=
  Metadata e "BYTES_PER_ELEMENT" (number e.bytes) ∧ Width e ∧
  (∀ k, v.span = some k → Trace (exactCount e.bytes k) () (k/e.bytes) ()) ∧
  Built (v.shape e.bytes) e n

theorem started_iff : Started v n e ↔ Allocated v n e :=
  ⟨fun ⟨a,b,div,ran⟩ => ⟨width_iff.mp a,width_get.mp b,
       fun k eq => exact_iff.mp (div k eq),built_iff.mp ran⟩,
    fun ⟨a,b,div,ran⟩ => ⟨width_iff.mpr a,width_get.mpr b,
       fun k eq => exact_iff.mpr (div k eq),built_iff.mpr ran⟩⟩

end JsProof.Test262.ResizeLength
