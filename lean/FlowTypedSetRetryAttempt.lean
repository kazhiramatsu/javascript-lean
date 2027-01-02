import FlowTypedSetRetryHeader
import FlowTypedResizeBlock
import FlowTypedTransferRaw
import FlowTypedTransferObserve

/-! A failed allocation leaves the old view live, and the explicit
harness sentinel can run only after a normal transfer. A successful
shrink instead requires rejection during target validation. -/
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
open Objects.TypedArrays.Transfer (End rawCopy)
open Flow.TypedTransfer (Cloned cloned_iff rawPort raw_models)
open Flow.Linear (Code require)
open DataViewFlow (Trace)
open TypedTransferPlans (run observe_iff)
open TypedSequencePlans (Eventually)
open Objects.Resizable (Block)
open TypedResizeComposition (adjust adjust_iff)
variable {z : End Bytes} {t : Block}

def classify (z : End Bytes) : Code Unit (Reason × End Bytes) :=
  match z.phase,z.status with
  | .target,.typeError => .done (.typeError,z)
  | .result,.normal => .done (.test262Error,z)
  | _,_ => .blocked "unexpected completion"

def output (a b : Witness) (h : Objects.Heap Bytes) : Reason → End Bytes
  | .typeError => ⟨.target,.typeError,h⟩
  | .test262Error => ⟨.result,.normal,{h with extra:=rawCopy a b 0 h.extra}⟩

def Side (a b : Witness) (n : Nat) (h : Objects.Heap Bytes) : Reason → Prop
  | .typeError => b.outOfBounds = true
  | .test262Error => Cloned a b 0 n n h.extra (rawCopy a b 0 h.extra)

def Called (a b : Witness) (n : Nat) (h : Objects.Heap Bytes) (r : Reason) :=
  (Eventually fun fuel =>
    Trace ((run (rawPort (slots a b) (load a b)) (context a b) (ops a b)
      h .start fuel).bind classify) () (r,output a b h r) ()) ∧ Side a b n h r

theorem classified : Trace (classify z) () (r,output a b h r) () ↔ z = output a b h r := by
  constructor
  · intro ok
    rw [Trace,Flow.VM.execution_iff,classify] at ok
    split at ok <;> cases ok <;> rfl
  · rintro rfl
    cases r <;> exact .refl

theorem called_iff : Called a b n h r ↔ Throws a b n h r := by
  rw [Called,observe_iff (ops:=ops a b) (raw_models _ _)]
  constructor
  · rintro ⟨⟨z,ran,observed⟩,condition⟩
    cases classified.mp observed
    cases r with
    | typeError => exact .rejected condition ran
    | test262Error => exact .sentinel ran (cloned_iff.mp condition)
  · intro ok
    cases ok with
    | rejected out ran => exact ⟨⟨_,ran,classified.mpr rfl⟩,out⟩
    | sentinel ran copy => exact ⟨⟨_,ran,classified.mpr rfl⟩,cloned_iff.mpr copy⟩

def Attempt (p : TypedSetRetry.Program) (e : Element) (resources : Bool) :=
  ∃ t, Trace (adjust bufferId (p.after*e.bytes) resources) (p.block e) resources t ∧
    Called (p.src e) (p.dst e t) p.count (heap t) (expected resources)

theorem attempt_iff : Attempt p e resources ↔
    ∃ t, Objects.Resizable.Resize bufferId (p.block e) (p.after*e.bytes) resources (resources,t) ∧
      Throws (p.src e) (p.dst e t) p.count (heap t) (expected resources) :=
  exists_congr fun _ => and_congr adjust_iff called_iff

end JsProof.Test262.TypedSetRetryComposition
