import Test262ErmFlowClients

/-!
Record the array contents after the entire queue drains separately from the client's earlier comparison.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmFlow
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
open UsingRun (Ticket Saved)
open ResourceEffect (hooks)
open ErmOrder (Method)


def dense (env : Env) (ns : List Nat) (s : State) : Option Unit := do
  let i ← ResourceEffect.ref env s.world "disposed"
  let o ← s.world.node i
  guard (Arrays.lengthOf o = some (ns.length,true))
  guard (ResourceEffect.Log.dense 0 (ns.map num) o)

theorem full_contents {env ns s} (ok : dense env ns s = some ()) :
    ∃ i o, ResourceEffect.ref env s.world "disposed" = some i ∧ s.world.node i = some o ∧
      Arrays.lengthOf o = some (ns.length,true) ∧
      ResourceEffect.Log.dense 0 (ns.map num) o = true := by
  obtain ⟨i,ref,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,len,arr⟩ := Assign.bind_some_iff.mp rest
  exact ⟨i,o,ref,node,gate.mp len,gate.mp arr⟩

def follow (p : Program) (a : Scope) (s : State) : Option State :=
  if p.form = .function false then immediate p a s else waited p a s

def Post (p : Program) (s : State) : Prop :=
  ErmAbrupt.Clean s ∧ s.executed = p.form.order ∧
    ErmAbrupt.receipt s p.form.output = some success

instance (p : Program) (s : State) : Decidable (Post p s) := by
  unfold Post
  infer_instance

def run (p : Program) : Option State := do
  let a ← setup p
  let s ← first p.form a
  let z ← follow p a s
  dense a.env p.full z
  guard (Post p z)
  pure z

structure Execution (p : Program) (s : State) : Prop where
  phases : ∃ a t, setup p = some a ∧ first p.form a = some t ∧
    follow p a t = some s ∧ dense a.env p.full s = some () ∧ Post p s

theorem executed {p s} (ok : run p = some s) : Execution p s := by
  obtain ⟨a,init,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨t,one,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨z,rest,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨⟨⟩,final,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨_,post,eq⟩ := Assign.bind_some_iff.mp tail
  cases eq
  exact ⟨a,t,init,one,rest,final,gate.mp post⟩

def Runs (p : Program) := ∃ s, run p = some s ∧ Execution p s
def approved (p : Program) := (run p).isSome

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · intro ok
    cases answer : run p with
    | none => rw [approved,answer] at ok; cases ok
    | some s => exact ⟨s,answer,executed answer⟩
  · rintro ⟨s,h,_⟩; rw [approved,h]; rfl

theorem delayed_final_push {x y ns} (ok : Runs ⟨.function false,x,y,ns⟩) :
    ∃ a t s, setup ⟨.function false,x,y,ns⟩ = some a ∧
      beginAwait a.env 1 a.y a.s = some t ∧ Overlap ⟨.function false,x,y,ns⟩ a t s ∧
      dense a.env [y.pushed,x.pushed] s = some () ∧ s.finished = some success ∧
      ErmAbrupt.receipt s 1 = some success := by
  obtain ⟨s,_,exec⟩ := ok
  obtain ⟨a,t,init,one,rest,full,post⟩ := exec.phases
  exact ⟨a,t,s,init,one,overlap rest,full,post.1.2.2.1,post.2.2⟩

end JsProof.Test262.ErmFlow
