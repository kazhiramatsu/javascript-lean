import Test262BufferSlotsDecode

/-!
The trace counts every assertion, successful detach and final projected buffer.
Strictness does not change getter receivers or global binding resolution in this fragment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferSlots
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers


structure Record where
  tests : Nat
  detachments : Nat
  buffers : List Slots
  deriving Lean.ToExpr, DecidableEq, Repr

def total : List Group → Nat
  | [] => 0
  | g :: gs => g.probes + total gs

def detaches : List Group → Nat
  | [] => 0
  | g :: gs => (if g.after.isSome then 1 else 0) + detaches gs

def Program.withDetach : Program → Bool
  | .batch gs => detaches gs != 0
  | _ => false

def Family.record (q : Family) (testType : Bool) : Record :=
  ⟨q.args.length + (if testType then 1 else 0) + (if q.copies then 1 else 0),
    0,q.slots.toList⟩

def run (_strict : Bool) : Program → Option Record
  | .batch gs => (batch gs).map fun ts => ⟨total gs,detaches gs,ts⟩
  | .prototype k => if onPrototype k then some ⟨1,0,[]⟩ else none
  | .calls k q ty => if calls k q ty then some (q.record ty) else none

inductive Runs (strict : Bool) : Program → Record → Prop
  | batch : Checked gs ts → Runs strict (.batch gs) ⟨total gs,detaches gs,ts⟩
  | prototype : Get (dispatch k) (realm k none false) 2 k.key (.object 2) 2
      (.typeError,realm k none false) → Runs strict (.prototype k) ⟨1,0,[]⟩
  | calls : extract k q.slots = some (.normal (.object 1),described k q.slots) →
      Denials k q ty → Runs strict (.calls k q ty) (q.record ty)

theorem Runs.result (done : Runs strict p r) : run strict p = some r := by
  cases done with
  | batch ok => rw [run,ok.finished]; rfl
  | prototype ok => simp only [run,onPrototype_iff.mpr ok,ite_true]
  | calls _ ok => simp only [run,calls_iff.mpr ok,ite_true]

theorem run_iff {strict p r} : run strict p = some r ↔ Runs strict p r := by
  refine ⟨?_,Runs.result⟩
  cases p with
  | batch gs =>
    rw [run]
    cases hit : batch gs with
    | none => intro eq; cases eq
    | some ts => intro eq; cases eq; exact .batch (batch_iff.mp hit)
  | prototype k =>
    rw [run]
    split
    next ok => intro eq; cases eq; exact .prototype (onPrototype_iff.mp ok)
    · intro eq; cases eq
  | calls k q ty =>
    rw [run]
    split
    next ok => intro eq; cases eq; exact .calls (extracted k q.slots).2.2 (calls_iff.mp ok)
    · intro eq; cases eq

theorem Runs.helper (done : Runs strict p r) :
    p.withDetach = (r.detachments != 0) := by
  cases done <;> rfl

theorem Runs.deterministic (a : Runs s p r) (b : Runs t p v) : r = v := by
  have b' := b.result
  have eq : run t p = run s p := by cases p <;> rfl
  rw [eq,a.result] at b'
  exact Option.some.inj b'

end JsProof.Test262.BufferSlots
