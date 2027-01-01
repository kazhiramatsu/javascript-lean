import FlowEffect

/-!
For a plan with no requests the only effects are reads, writes and
possible failure. Structural evaluation gives a functional semantics for
this fragment. Its equivalence to Runs also supplies the general Effect
and VM rules for nested expressions and destructive descriptor probes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.Linear

abbrev Code (W : Type) := Plan W Empty Empty

variable {W A B : Type} {s t : W} {a : A}

def expansion : Expansion W Empty Empty := Empty.elim
abbrev machine : System W Empty Empty := plain expansion

def effect : Code W A → Effect.Step W A
  | .done a,s => some (a,s)
  | .blocked _,_ => none
  | .read k,s => effect (k s) s
  | .write u x,_ => effect x u
  | .request q _,_ => nomatch q

theorem implements (x : Code W A) : Effect.Implements machine x (effect x) := by
  intro s a t
  induction x generalizing s with
  | done => exact Effect.Implements.done _
  | blocked => exact Effect.Implements.blocked _
  | read k ih => exact Runs.read_iff.trans (ih s)
  | write _ _ ih => exact Runs.write_iff.trans ih
  | request q _ => exact nomatch q

theorem runs_iff {x : Code W A} : Runs machine x s a t ↔ effect x s = some (a,t) :=
  implements x

theorem trace_iff {x : Code W A} :
    VM.Trace expansion (VM.start x s) (VM.start (.done a) t) ↔ effect x s = some (a,t) :=
  VM.execution_iff.trans runs_iff

theorem sequence (x : Code W A) (k : A → Code W B) (s : W) :
    effect (x.bind k) s = (effect x s >>= fun r => effect (k r.1) r.2) := by
  induction x generalizing s with
  | done | blocked => rfl
  | read f ih => exact ih s s
  | write u _ ih => exact ih u
  | request q _ => exact nomatch q

theorem action (f : Effect.Step W A) (reason : String) (s : W) :
    effect (.action f reason) s = f s := by
  rw [Plan.action,effect]
  cases f s with
  | none => rfl
  | some r => cases r; rfl

def fetch (value : Option A) (k : A → Code W B) : Code W B :=
  match value with
  | some a => k a
  | none => .blocked "missing operand"

def insist (ok : Bool) (x : Code W A) : Code W A :=
  if ok then x else .blocked "failed check"

theorem lookup (value : Option A) (k : A → Code W B) (s : W) :
    effect (fetch value k) s = (value >>= fun a => effect (k a) s) := by
  cases value <;> rfl

theorem test (ok : Bool) (x : Code W A) (s : W) :
    effect (insist ok x) s = ((guard ok : Option Unit) >>= fun _ => effect x s) := by
  cases ok <;> rfl

theorem joined {x : Code W A} {k : A → Code W B} {b : B} :
    Runs machine (x.bind k) s b t ↔
    ∃ a u, effect x s = some (a,u) ∧ Runs machine (k a) u b t := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨_,_,left,right⟩; exact ⟨_,_,runs_iff.mp left,right⟩
  · rintro ⟨_,_,left,right⟩; exact ⟨_,_,runs_iff.mpr left,right⟩

end JsProof.Flow.Linear
