import Test262AtomicRevalidateGate

/-!
The testAtomics.js helper creates two views over one resizable buffer. Each stage observes the capacity left by the previous stage. Index conversion mutates that state exactly once. Capacity restoration precedes the final two calls. All byte arithmetic uses the witness captured before invoking the index object's method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicRevalidate
open Objects.TypedArrays (Element View Witness)
open Objects.DataViews (Format Span Bytes zeros)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Target Request Location Fault Read)
open AtomicCell (Step Call Log)
open TypedArrayResize (format reallocate ZeroBlock)
open TypedArrayStates (bufferId)
open TypedArraySetup (Extent)

inductive Stage where
  | fixed | second | first | restoreFixed | restoreAuto
  deriving Lean.ToExpr, DecidableEq, Repr

def stages : List Stage := [.fixed,.second,.first,.restoreFixed,.restoreAuto]

def Stage.isFixed : Stage → Bool
  | .fixed | .restoreFixed => true
  | _ => false

def Stage.before (w : Nat) : Stage → Nat
  | .second => 4*w-1
  | .first => 2*w-1
  | _ => 4*w

def Stage.count : Stage → Nat
  | .fixed | .restoreFixed => 2
  | .second => 3
  | .first => 1
  | .restoreAuto => 4

def Stage.after (w : Nat) : Stage → Nat
  | .fixed => 4*w-1
  | .second => 2*w-1
  | .first => w-1
  | _ => 4*w

def Stage.resizes : Stage → Bool
  | .fixed | .second | .first => true
  | _ => false

def Stage.index : Stage → Nat
  | .first => 0
  | .restoreAuto => 3
  | _ => 1

def Stage.address (w : Nat) : Stage → Nat
  | .first => 0
  | .second => w
  | _ => 3*w

def Stage.view (e : Element) (stage : Stage) : View :=
  if stage.isFixed then ⟨e,bufferId,2*e.bytes,some 2⟩ else ⟨e,bufferId,0,none⟩

def Stage.record (e : Element) (stage : Stage) : Witness :=
  ⟨if stage.isFixed then TypedArrayStates.targetId else TypedArrayStates.firstId,
    stage.view e,.live (stage.before e.bytes)⟩

def Stage.extent (w : Nat) (stage : Stage) : Extent := ⟨stage.before w,4*w⟩

def Stage.resized (w : Nat) (stage : Stage) : Extent := ⟨stage.after w,4*w⟩

theorem Stage.bounds (e : Element) (q : Stage) :
    (q.record e).length = some q.count ∧ q.index < q.count ∧
    (q.record e).view.element = e ∧
    q.index * e.bytes + (q.record e).view.offset = q.address e.bytes := by
  cases q <;> cases e <;> exact ⟨rfl,by decide,rfl,rfl⟩

theorem Stage.order (w : Nat) :
    fixed.resized w = second.extent w ∧ second.resized w = first.extent w ∧
    first.resized w = ⟨w-1,4*w⟩ ∧
    (first.resized w).resize (4*w) true = (true,restoreFixed.extent w) ∧
    restoreFixed.resized w = restoreAuto.extent w ∧ restoreAuto.resized w = ⟨4*w,4*w⟩ := by
  refine ⟨rfl,rfl,rfl,?_,rfl,rfl⟩
  change Extent.resize ⟨w-1,4*w⟩ (4*w) true = _
  rw [Extent.resize]
  exact ite_eq_left (Bool.and_eq_true _ _ |>.mpr ⟨rfl,decide_eq_true (Nat.le_refl _)⟩)

structure Effects where
  capacity : Extent
  calls : Nat
  deriving Repr, DecidableEq

def Stage.valueOf (e : Element) (q : Stage) : Request Effects := fun s =>
  let b := if q.resizes then (s.capacity.resize (q.after e.bytes) true).2 else s.capacity
  (AtomicAccess.numberIndex (.ofNat q.index),⟨b,s.calls+1⟩)

theorem Stage.callback (q : Stage) (e : Element) (n : Nat) :
    q.valueOf e ⟨q.extent e.bytes,n⟩ =
      (.ok q.index,⟨q.resized e.bytes,n+1⟩) := by
  cases q <;> cases e <;> rfl

def Stage.location (e : Element) (q : Stage) : Location :=
  ⟨q.record e,q.index,q.address e.bytes⟩

theorem Stage.accessed (q : Stage) (step : Step) (kind : AtomicCell.lane e = true) (n : Nat) :
    AtomicAccess.access step.operation ⟨some (q.record e),false⟩ (q.valueOf e)
      ⟨q.extent e.bytes,n⟩ = (.ok (q.location e),⟨q.resized e.bytes,n+1⟩) := by
  obtain ⟨length,small,element,address⟩ := q.bounds e
  apply AtomicAccess.reached_iff.mpr
  refine ⟨⟨q.record e,q.count⟩,q.index,AtomicAccess.checked_iff.mpr ?_,q.callback e n,small,?_⟩
  · refine ⟨rfl,length,?_,?_⟩
    · change step.operation.accepts (q.record e).view.element = true
      rw [element]
      exact AtomicCell.accepted step kind
    · intro waits
      rw [(AtomicCell.not_waiting step).2] at waits
      cases waits
  · change q.location e = ⟨q.record e,q.index,
      q.index*(q.record e).view.element.bytes+(q.record e).view.offset⟩
    rw [element,address]
    rfl

def Stage.expected : Stage → Check
  | .fixed => .error .typeError
  | .second | .first => .error .rangeError
  | .restoreFixed | .restoreAuto => .proceed

theorem Stage.outcome (q : Stage) (e : Element) :
    gate .draft (q.view e) (q.address e.bytes) (q.after e.bytes) = q.expected := by
  cases q <;> cases e <;> rfl

theorem Stage.disagrees (e : Element) (wide : 1 < e.bytes) :
    gate .published (second.view e) (second.address e.bytes) (second.after e.bytes) =
        .proceed ∧
    gate .published (first.view e) (first.address e.bytes) (first.after e.bytes) =
        .proceed ∧
    second.after e.bytes < second.address e.bytes + e.bytes ∧
    first.after e.bytes < first.address e.bytes + e.bytes := by
  cases e <;> first | contradiction | exact ⟨rfl,rfl,by decide,by decide⟩

end JsProof.Test262.AtomicRevalidate
