import Test262ErmFailureCatch

/-!
All visible promise outcomes, helper jobs, handled rejections and completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmFailure
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame)

open ResourceQueue (Task State promise settle subscribe thenDo)
open ResourceStack (load gate Reads load_iff)
open ResourceEffect (Env resolve)
open ResourcePromise (success)
open ResourceEffect.Jobs (Machine waitFor unpack pack pop)
open Resources (Cursor Invocation)
open ErmState (fire returned)
open ResourceEffect (callback)

def Program.schedule (p : Program) : List Task :=
  [.dispose 2,.adopt 6 1,.forward 4 5,.checkType p.ctor 6,.forward 1 7,.complete 0] ++
    match p with
    | .single .. => [.observe]
    | .pair .. => [.dispose 9,.relay 8,.complete 0,.observe]

def receipt (s : State) (n : Nat) := ErmClosed.outcome (s.jobs.lookup n)
def failure (e : ObjectId) := some (Async.Outcome.rejected (.object e))

def Second (p : Program) (first last : ObjectId) (s : State) : Prop :=
  match p with
  | .single .. => first = last ∧ s.jobs.fresh = 8
  | .pair .. => first ≠ last ∧ s.jobs.fresh = 11 ∧ receipt s 8 = some success ∧
      receipt s 9 = failure last ∧ receipt s 10 = failure last

instance (p : Program) (a b : ObjectId) (s : State) : Decidable (Second p a b s) := by
  cases p <;> unfold Second <;> infer_instance

def Post (p : Program) (first last : ObjectId) (s : State) : Prop :=
  Second p first last s ∧ receipt s 0 = some success ∧ receipt s 1 = some success ∧
    receipt s 2 = failure first ∧ receipt s 3 = failure first ∧ receipt s 4 = failure first ∧
    receipt s 5 = some success ∧ receipt s 6 = some success ∧ receipt s 7 = some success ∧
    s.executed = p.schedule ∧ s.finished = some success ∧ s.jobs.queue = [] ∧ s.jobs.unhandled = []

instance (p : Program) (a b : ObjectId) (s : State) : Decidable (Post p a b s) := by
  unfold Post
  infer_instance

def root := ErmOrder.root.2

def run (p : Program) : Option State := do
  let (c,h) ← capture root.world p
  let a ← check p c {root with world := h}
  let b ← finalCall p c a
  let t ← settle b.queue 0
  let u ← ResourceQueue.step t
  guard (Post p a.error b.error u)
  return u

structure Execution (p : Program) (u : State) : Prop where
  phases : ∃ c h a b t, capture root.world p = some (c,h) ∧
    check p c {root with world := h} = some a ∧ finalCall p c a = some b ∧
    settle b.queue 0 = some t ∧ ResourceQueue.Executes t u ∧ Post p a.error b.error u

theorem executed {p u} (ok : run p = some u) : Execution p u := by
  obtain ⟨⟨c,h⟩,pair,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨a,check,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨b,last,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨t,done,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨s,step,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨_,post,eq⟩ := Assign.bind_some_iff.mp tail
  cases eq
  exact ⟨c,h,a,b,t,pair,check,last,done,ResourceQueue.step_iff.mp step,gate.mp post⟩

def Runs (p : Program) := ∃ s, run p = some s ∧ Execution p s
def approved (p : Program) := (run p).isSome

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · intro ok
    cases eq : run p with
    | none => rw [approved,eq] at ok; cases ok
    | some s => exact ⟨s,eq,executed eq⟩
  · rintro ⟨s,h,_⟩; rw [approved,h]; rfl

end JsProof.Test262.ErmFailure
