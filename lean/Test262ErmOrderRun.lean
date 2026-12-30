import Test262ErmOrderStep

/-!
Check each created promise and its outcome, including the return from defer expression arrows.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmOrder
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

def receipt (s : State) (i : Nat) := ErmClosed.outcome (s.jobs.lookup i)

def Returns (a : Action) (s : State) : Prop :=
  match a with
  | .one _ => receipt s 3 = some success
  | .around true .. =>
    receipt s 3 = some (.fulfilled (.scalar (.number (.ofNat 1)))) ∧
    receipt s 4 = some success ∧
    receipt s 5 = some (.fulfilled (.scalar (.number (.ofNat 3))))
  | _ => receipt s 3 = some success ∧ receipt s 4 = some success ∧ receipt s 5 = some success

instance (a : Action) (s : State) : Decidable (Returns a s) := by
  cases a with
  | around expr _ _ _ => cases expr <;> unfold Returns <;> infer_instance
  | one _ | twice _ _ _ _ => unfold Returns; infer_instance

def Post (a : Action) (s : State) : Prop :=
  receipt s 0 = some success ∧ receipt s 1 = some success ∧ receipt s 2 = some success ∧
  Returns a s ∧ s.executed = a.schedule ∧ s.finished = some success ∧
  s.jobs.queue = [] ∧ s.jobs.unhandled = []

instance (a : Action) (s : State) : Decidable (Post a s) := by
  unfold Post
  infer_instance

def run (p : Program) : Option State := do
  let f ← setup p.action
  let m ← begin f.env {world := f.heap} p.action.receiver
  let n ← listen p.action f.env m
  let z ← drain p f.env p.action.schedule n
  guard (z.suspended.isNone)
  guard (Post p.action z.queue)
  return z.queue

def approved (p : Program) : Bool := (run p).isSome

def Runs (p : Program) : Prop := ∃ f m n s,
  setup p.action = some f ∧ begin f.env {world := f.heap} p.action.receiver = some m ∧
  Started f.env {world := f.heap} p.action.receiver m ∧
  listen p.action f.env m = some n ∧ Trace p f.env p.action.schedule n ⟨s,none⟩ ∧ Post p.action s

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · intro ok
    cases answer : run p with
    | none => rw [approved,answer] at ok; cases ok
    | some s =>
      obtain ⟨f,init,rest⟩ := Assign.bind_some_iff.mp answer
      obtain ⟨m,enter,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨n,listen,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨⟨q,saved⟩,exec,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨_,empty,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨_,post,last⟩ := Assign.bind_some_iff.mp rest
      cases saved with
      | some _ => cases empty
      | none => exact ⟨f,m,n,q,init,enter,started enter,listen,trace_iff.mp exec,gate.mp post⟩
  · rintro ⟨f,m,n,s,init,enter,_,heard,ran,post⟩
    have good : run p = some s :=
      Assign.bind_some_iff.mpr ⟨f,init,
        Assign.bind_some_iff.mpr ⟨m,enter,
        Assign.bind_some_iff.mpr ⟨n,heard,
        Assign.bind_some_iff.mpr ⟨⟨s,none⟩,trace_iff.mpr ran,
        Assign.bind_some_iff.mpr ⟨(),rfl,
        Assign.bind_some_iff.mpr ⟨(),gate.mpr post,rfl⟩⟩⟩⟩⟩⟩
    rw [approved,good]; rfl

end JsProof.Test262.ErmOrder
