import Test262ErmAbruptPlan

/-!
Keep all actual promise outcomes and require a single successful harness report with the exact timing derived from the syntax.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmAbrupt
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

def scalar (n : Nat) := some (Async.Outcome.fulfilled (.scalar (.number (.ofNat n))))

def Extra (p : Program) (e : ObjectId) (s : State) : Prop :=
  match p with
  | .method .delayed .. => receipt s 3 = ErmFailure.failure e ∧ receipt s 4 = scalar 0
  | .method .fallback .. => receipt s 3 = ErmFailure.failure e
  | .mixed true _ _ r _ | .user false _ r _ => receipt s 3 = scalar r
  | _ => True

instance (p : Program) (e : ObjectId) (s : State) : Decidable (Extra p e s) := by
  cases p with
  | method k _ _ => cases k <;> unfold Extra <;> infer_instance
  | mixed b _ _ _ _ | user b _ _ _ => cases b <;> unfold Extra <;> infer_instance
  | absent _ _ => unfold Extra; infer_instance

def inspect (p : Program) (outer : Env) (e : ObjectId) (s : State) : Option Unit := do
  guard (Extra p e s)
  guard (s.executed = p.delay.order p.ctor ++ [.observe])
  match p.message with
  | some msg => guard (load .async s.world e "message" = some (.primitive (.text msg)))
  | none =>
    guard (s.world.extra.errorData e)
    let i ← ResourceEffect.ref outer s.world "values"
    let o ← s.world.node i
    guard (Arrays.lengthOf o = some (0,true))

def run (p : Program) : Option State := do
  let f ← p.starts
  guard (load .async f.heap 2 p.target = some (.object p.ctor))
  let c := ErmFailure.client {world := f.heap}
  let b ← prepared p c.state.world
  let w ← launch c.body c.state b
  let out ← handle p.ctor c w
  let u ← done out.queue
  inspect p f.env out.error u
  pure u

structure Execution (p : Program) (s : State) : Prop where
  trace : ∃ f c b w out,
    p.starts = some f ∧ Reads .async f.heap 2 p.target (.object p.ctor) ∧
    c = ErmFailure.client {world := f.heap} ∧
    prepared p c.state.world = some b ∧
    Unwinds c.body b.frame.env b.items b.prior {c.state with world := b.frame.heap} w ∧
    Handled p.ctor c w out ∧ done out.queue = some s ∧ Clean s ∧
    inspect p f.env out.error s = some () ∧ s.executed = p.delay.order p.ctor ++ [.observe]

theorem executed {p s} (ok : run p = some s) : Execution p s := by
  obtain ⟨f,outer,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,target,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨b,block,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨w,exec,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨out,check,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨u,done,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨⟩,post,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  obtain ⟨_,_,_,clean⟩ := completed done
  have read := post
  obtain ⟨_,_,tail⟩ := Assign.bind_some_iff.mp read
  obtain ⟨_,order,_⟩ := Assign.bind_some_iff.mp tail
  exact ⟨f,_,b,w,out,outer,load_iff.mp (gate.mp target),rfl,block,
    unwind_sound exec,handled check,done,clean,post,gate.mp order⟩

def Runs (p : Program) := ∃ s, run p = some s ∧ Execution p s
def approved (p : Program) := (run p).isSome

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · intro ok
    cases eq : run p with
    | none => rw [approved,eq] at ok; cases ok
    | some t => exact ⟨t,eq,executed eq⟩
  · rintro ⟨s,h,_⟩; rw [approved,h]; rfl

end JsProof.Test262.ErmAbrupt
