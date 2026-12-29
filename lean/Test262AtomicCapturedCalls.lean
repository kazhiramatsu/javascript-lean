import Test262AtomicCapturedEffect

/-!
A generic comparison isolates the difference between the captured and updated witness. On expansion the assertion gets RangeError and later conversions never run. A private notification with a missing count still returns zero after losing its only element.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicCaptured
open Objects.TypedArrays (Element Fixed Witness Capacity)
open Objects.DataViews (Format Span Bytes zeros)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text)
open AtomicAccess (Target Request Location Fault Read)
open TypedArrayStates (Layout targetId bufferId)
open TypedArraySetup (Extent)
open AtomicCell (Step Call Log)

inductive Form where
  | missing
  | count
  | wait
  | waitAsync
  deriving Lean.ToExpr, Repr

def Form.op : Form → AtomicAccess.Op
  | .missing | .count => .notify
  | .wait => .wait
  | .waitAsync => .waitAsync

def Form.raises : Form → Bool
  | .missing => false
  | _ => true

def Form.result : Form → Except Fault Nat
  | .missing => .ok 0
  | _ => .error .rangeError

def Form.target (m : Change) : Target := ⟨some m.before,m.shared⟩

def isShared (wasShared : Bool) : Capacity → Bool
  | .detached => false
  | .live _ => wasShared

abbrev Resume := Location → State → Except Fault Nat × State

/-- A missing count means positive infinity. The only continuation
reachable for a private call immediately returns zero. All possible
count/value/timeout callbacks and shared queue effects are in resume. -/
def Form.rest (m : Change) (form : Form) (resume : Resume) (loc : Location) (s : State) :=
  match form with
  | .missing =>
    if isShared m.shared s.capacity then resume loc s else (Except.ok 0,s)
  | _ => resume loc s

def Form.perform (m : Change) (form : Form) (resume : Resume) :=
  AtomicAccess.invoke form.op (Form.target m) m.convert (form.rest m resume)

def Form.compatible (m : Change) (form : Form) :=
  decide (form.raises = m.growing) && (!form.op.waits || m.shared)

theorem compatible_iff {m : Change} {f : Form} :
    f.compatible m = true ↔ f.raises = m.growing ∧ (f.op.waits = true → m.shared = true) := by
  cases f <;> cases m <;> decide

theorem saved {f : Form} (good : f.compatible m = true) :
    AtomicAccess.validate f.op (Form.target m) = some ⟨m.before,m.count⟩ := by
  refine AtomicAccess.checked_iff.mpr ⟨rfl,m.witness.1,?_,(compatible_iff.mp good).2⟩
  rfl

/-- Changing the external state cannot change which count was
captured. Re-running validation in the new state can differ. -/
theorem stale {req : Request S} (old : AtomicAccess.validate op x = some before)
    (fresh : AtomicAccess.validate op y = some after) (moved : req s = (.ok i,t))
    (outside : before.count ≤ i) (inside : i < after.count) :
    AtomicAccess.access op x req s = (.error .rangeError,t) ∧
      AtomicAccess.access op y (fun now => (.ok i,now)) t = (.ok (after.loc i),t) :=
  ⟨AtomicAccess.too_large old moved outside,
    AtomicAccess.reached_iff.mpr ⟨_,_,fresh,rfl,inside,rfl⟩⟩

theorem grew {m : Change} {f : Form} (good : f.compatible m = true) (expands : m.growing = true) (prior : Nat) :
    AtomicAccess.access f.op (Form.target m) m.convert (m.begin prior) =
      (.error .rangeError,m.endState prior) ∧
    AtomicAccess.access f.op ⟨some m.after,m.shared⟩ (fun now => (.ok 0,now)) (m.endState prior) =
      (.ok ((AtomicAccess.Checked.mk m.after 1).loc 0),m.endState prior) := by
  have fresh : AtomicAccess.validate f.op ⟨some m.after,m.shared⟩ = some ⟨m.after,1⟩ :=
    AtomicAccess.checked_iff.mpr ⟨rfl,m.witness.2.2.2.1 expands,rfl,(compatible_iff.mp good).2⟩
  refine stale (saved good) fresh (m.effect prior).2 ?_ (Nat.zero_lt_succ 0)
  change m.count ≤ 0
  rw [Change.count,ite_eq_left expands]; exact Nat.le_refl _

theorem shrank {m : Change} {f : Form} (good : f.compatible m = true) (loss : m.growing = false) (prior : Nat) :
    AtomicAccess.access f.op (Form.target m) m.convert (m.begin prior) =
      (.ok ((AtomicAccess.Checked.mk m.before m.count).loc 0),m.endState prior) ∧
     m.after.byteLength = 0 ∧ isShared m.shared (m.endState prior).capacity = false := by
  have inside : 0 < m.count := by rw [Change.count,loss]; decide
  refine ⟨AtomicAccess.reached_iff.mpr ⟨_,_,saved good,(m.effect prior).2,inside,rfl⟩,?_⟩
  cases m <;> cases loss <;> exact ⟨rfl,rfl⟩

theorem observed {f : Form} (good : f.compatible m = true) (prior : Nat) (resume : Resume) :
    f.perform m resume (m.begin prior) = (f.result,m.endState prior) := by
  unfold Form.perform AtomicAccess.invoke
  have form := (compatible_iff.mp good).1
  cases h : m.growing with
  | true =>
    rw [(grew good h prior).1]
    rw [h] at form
    cases f <;> cases form <;> rfl
  | false =>
    obtain ⟨reached,_,privateNow⟩ := shrank good h prior
    rw [reached]
    rw [h] at form
    cases f <;> cases form
    dsimp only [Form.rest]
    rw [privateNow]; rfl

end JsProof.Test262.AtomicCaptured
