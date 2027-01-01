import FlowClassDispatch

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ClassFlow
open Values Objects
open Flow (Plan Runs)
open Flow.Effect (Implements)

variable {α β : Type} {sys : System}

def fetch (f : Store → Option α) (k : α → ProgramStep β) : ProgramStep β :=
  .read fun h => choose (f h) k

theorem fetched {f : Store → Option α} {k : α → ProgramStep β}
    {g : α → Flow.Effect.Step Store β} (ok : ∀ a, Implements sys (k a) (g a)) :
    Implements sys (fetch f k) (fun h => (f h).bind (fun a => g a h)) := by
  intro s a t
  dsimp only
  rw [fetch,Runs.read_iff]
  cases f s with
  | some a => exact ok a
  | none => exact Implements.blocked _

def action (n : Nat) (k : Frame) : Action → Operation Datum
  | .read base label => readSlot n (k.address base label)
  | .write base label rhs => writeSlot n (k.address base label) (k.eval rhs)
  | .call base label arg => callSlot n (k.address base label) (k.eval arg)
  | .publicCall name => fetch (fun h => publicMethod h k.receiver name)
      (fun id => send n id k.receiver .undef)
  | .value a => .done (.normal (k.eval a))
  | .raiseHarness msg => .read fun h =>
      let out := throwHarness h msg
      .write out.2 (.done out.1)
  | .raiseType => .done .typeError
  | .raisePrimitive a => .done (.throwValue (.primitive (k.eval a)))
  | .capture a => .read fun h =>
      .write {h with extra := {h.extra with cell := k.eval a}} (.done (.normal (k.eval a)))
  | .scale divide a factor => choose (scaled divide (k.eval a) factor)
      (fun v => .done (.normal v))

theorem action_iff {n : Nat} (ih : CallsAt sys n) (k : Frame) (a : Action) :
    Implements sys (action n k a) (fun h => perform (applyCode n) h k a) := by
  cases a with
  | read => exact read_slot ih _
  | write => exact write_slot ih _ _
  | call => exact call_slot ih _ _
  | publicCall name =>
    exact fetched (f := fun h => publicMethod h k.receiver name)
      (k := fun id => send n id k.receiver .undef)
      (g := fun id => applyCode n id k.receiver .undef) (fun id => ih _ _ _)
  | value | raiseType | raisePrimitive => exact Implements.done _
  | raiseHarness msg =>
    intro s a t
    rw [action,Runs.read_iff,Runs.write_iff,Runs.done_iff]
    dsimp only [perform]
    rw [Option.some.injEq,pair_iff]
  | capture =>
    intro s a t
    rw [action,Runs.read_iff,Runs.write_iff]
    exact Implements.done _
  | scale divide a factor =>
    intro s b t
    dsimp only [action,perform]
    cases scaled divide (k.eval a) factor with
    | none => exact Implements.blocked _
    | some v => exact Implements.done _

def body (n : Nat) (k : Frame) (b : Body) : Operation Datum :=
  match b.effect with
  | none => action n k b.result
  | some a => Flow.ObjectEffect.next (action n k a) (fun _ => action n k b.result)

theorem body_iff {n : Nat} (ih : CallsAt sys n) (k : Frame) (b : Body) :
    Implements sys (body n k b) (fun h => bodyRun (applyCode n) h k b) := by
  intro h out t
  dsimp only [body,bodyRun]
  cases b.effect with
  | none => exact action_iff ih _ _
  | some a =>
    exact Flow.ObjectEffect.chain (action_iff ih k a)
      (fun _ => action_iff ih k b.result)

def expand : Flow.Expansion Store Dispatch Reply
  | ⟨0,_,_,_⟩ => .blocked "class call depth"
  | ⟨n+1,id,r,arg⟩ => fetch (fun h => lookup id h.extra.functions)
      (fun c => body n ⟨c.owner,r,arg⟩ c.body)

abbrev machine := Flow.plain expand

theorem calls (n : Nat) : CallsAt machine n := by
  induction n with
  | zero =>
    intro i r a
    apply Implements.send (ready := fun _ => trivial)
    exact Implements.blocked _
  | succ n ih =>
    intro i r a
    apply Implements.send (ready := fun _ => trivial)
    exact fetched (f := fun h => lookup i h.extra.functions)
      (k := fun c => body n ⟨c.owner,r,a⟩ c.body)
      (g := fun c h => bodyRun (applyCode n) h ⟨c.owner,r,a⟩ c.body)
      (fun c => body_iff ih _ _)

def receiver (i : Invocation) (source : ObjectId) (h : Store) : Option ObjectId :=
  match i.receiver with
  | none => some source
  | some r => bound h r

def call (n : Nat) (i : Invocation) : Operation Datum :=
  fetch (fun h => bound h i.source) fun source =>
  fetch (fun h => publicMethod h source i.method) fun id =>
  fetch (receiver i source) fun r =>
  send n id r i.arg

private theorem explicit_call (n : Nat) (i : Invocation) :
    Implements machine (call n i) (fun h => (bound h i.source).bind fun source =>
      (publicMethod h source i.method).bind fun id => (receiver i source h).bind fun r =>
      applyCode n id r i.arg h) := by
  unfold call
  refine fetched (g := fun source h => (publicMethod h source i.method).bind fun id =>
    (receiver i source h).bind fun r => applyCode n id r i.arg h) ?_
  intro source
  refine fetched (g := fun id h => (receiver i source h).bind fun r =>
    applyCode n id r i.arg h) ?_
  intro id
  exact fetched (f := receiver i source) (k := fun r => send n id r i.arg)
    (g := fun r => applyCode n id r i.arg) (fun r => calls n _ _ _)

theorem call_iff (n : Nat) (i : Invocation) :
    Implements machine (call n i) (fun h => invoke (applyCode n) h i) := by
  obtain ⟨s,m,r,a⟩ := i
  cases r <;> exact explicit_call n _

end JsProof.Test262.Classes.ClassFlow
