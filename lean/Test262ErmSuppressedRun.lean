import Test262ErmSuppressedCatch

/-!
Tie the FIFO witness, two fresh wrappers and both earlier lexical values to the final state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmSuppressed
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
open ErmAbrupt (Block Wave Delay Decl Unwinds Handled Bound)

open ErmAbrupt (receipt)

def culprit (s : State) (id : Nat) (v : V) : Prop :=
  ∃ r, pack (.error v) = some r ∧ receipt s id = some r

def potential (s : State) (id : Nat) (v : V) := (pack (.error v)).isSome &&
  decide (receipt s id = pack (.error v))

theorem potential_iff {s id v} : potential s id v = true ↔ culprit s id v := by
  cases eq : pack (.error v) with
  | none =>
    constructor
    · intro h; rw [potential,eq] at h; cases h
    · rintro ⟨r,hit,_⟩; rw [eq] at hit; cases hit
  | some r =>
    constructor
    · intro h
      rw [potential,eq] at h
      exact ⟨r,eq,of_decide_eq_true (Bool.and_eq_true_iff.mp h).2⟩
    · rintro ⟨v,hit,settled⟩
      rw [eq] at hit
      cases hit
      rw [potential,eq,settled]
      exact Bool.and_eq_true_iff.mpr ⟨rfl,decide_eq_true rfl⟩

def Extra (exit : Exit) (c : Capture) (b : ObjectId) (s : State) : Prop :=
  match exit with
  | .resources _ true .. =>
    s.jobs.fresh = 11 ∧ potential s 3 c.prev = true ∧ potential s 10 c.prev = true ∧
    receipt s 8 = some success ∧ receipt s 9 = ErmFailure.failure b
  | _ => s.jobs.fresh = 9 ∧ receipt s 7 = some success ∧ receipt s 8 = ErmFailure.failure b

instance (exit : Exit) (c : Capture) (b : ObjectId) (s : State) :
    Decidable (Extra exit c b s) := by
  cases exit with
  | resources _ async _ _ => cases async <;> unfold Extra <;> infer_instance
  | user _ => unfold Extra; infer_instance

def Exit.order (e : Exit) :=
  e.delay.order 38 ++ match e with
    | .resources _ true .. => [.dispose 9,.relay 8,.complete 0,.observe]
    | _ => [.relay 7,.complete 0,.observe]

def confirm (p : Program) (c : Capture) (i j : ObjectId) (s : State) : Option Unit := do
  fields s.world i c.err c.prev
  fields s.world j c.err c.prev
  guard (Extra p.exit c j s)
  guard (s.executed = p.exit.order)

def root := ErmFailure.root

def run (p : Program) : Option State := do
  let (c,h) ← capture p root.world
  guard (load .async h 2 "SuppressedError" = some (.object 38))
  let a := ErmFailure.client {root with world := h}
  let b ← setup p c a.state.world
  let w ← ErmAbrupt.launch a.body a.state b
  let t ← ErmAbrupt.handle 38 a w
  let u ← again p c t
  let v ← ErmAbrupt.done u.queue
  confirm p c t.error u.error v
  pure v

structure Execution (p : Program) (v : State) : Prop where
  witness : ∃ c h a b w t u,
    capture p root.world = some (c,h) ∧ Reads .async h 2 "SuppressedError" (.object 38) ∧
    a = ErmFailure.client {root with world := h} ∧ setup p c a.state.world = some b ∧
    Unwinds a.body b.frame.env b.items b.prior {a.state with world := b.frame.heap} w ∧
    Handled 38 a w t ∧ Second p c t u ∧ ErmAbrupt.done u.queue = some v ∧
    ErmAbrupt.Clean v ∧ Fields v.world t.error c.err c.prev ∧
    Fields v.world u.error c.err c.prev ∧ u.error ≠ t.error ∧
    Extra p.exit c u.error v ∧ v.executed = p.exit.order

theorem executed {p v} (ok : run p = some v) : Execution p v := by
  obtain ⟨⟨c,h⟩,seed,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,ctor,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨b,prepare,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨w,first,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨t,helper,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨u,last,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨v,done,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨⟨⟩,post,endState⟩ := Assign.bind_some_iff.mp tail
  cases endState
  obtain ⟨⟨⟩,one,post⟩ := Assign.bind_some_iff.mp post
  obtain ⟨⟨⟩,two,post⟩ := Assign.bind_some_iff.mp post
  obtain ⟨_,answers,order⟩ := Assign.bind_some_iff.mp post
  have second := repeated last
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,read⟩ := second.trace
  obtain ⟨_,_,_,diff,_⟩ := inspected read
  obtain ⟨_,_,_,clean⟩ := ErmAbrupt.completed done
  exact ⟨c,h,_,b,w,t,u,seed,load_iff.mp (gate.mp ctor),rfl,prepare,ErmAbrupt.unwind_sound first,
    ErmAbrupt.handled helper,second,done,clean,seen one,seen two,diff,gate.mp answers,gate.mp order⟩

def Runs (p : Program) := ∃ s, run p = some s ∧ Execution p s
def approved (p : Program) := (run p).isSome

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · intro ok
    cases eq : run p with
    | none => rw [approved,eq] at ok; cases ok
    | some t => exact ⟨t,eq,executed eq⟩
  · rintro ⟨s,h,_⟩; rw [approved,h]; rfl

end JsProof.Test262.ErmSuppressed
