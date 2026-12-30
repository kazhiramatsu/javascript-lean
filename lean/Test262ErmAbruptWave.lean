import Test262ErmAbruptRecord

/-!
The same FIFO queue carries disposer, Await and caller reactions. Unexpected additional suspensions fail closed.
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

structure Block where
  frame : Frame
  prior : Saved
  items : List Entry

inductive Delay where
  | now
  | once
  | later (message : Text)
  deriving Repr, Lean.ToExpr

structure Suspension where
  env : Env
  prior : Saved
  slot : Nat
  rest : List Entry
  late : Option Text

structure Wave where
  resume : Option Suspension
  state : State

def Wave.delay (w : Wave) : Delay :=
  match w.resume with
  | none => .now
  | some x => match x.late with
    | none => .once
    | some msg => .later msg

def refuse (body : Nat) (s : State) (r : Saved) : Option Wave := do
  let .error (.object i) := r | none
  return ⟨none,← settle s body (.rejected (.object i))⟩

def pause (body : Nat) (env : Env) (prior : Saved) (xs : List Entry)
    (slot : Nat) (late : Option Text) (s : State) : Option Wave := do
  let t ← subscribe s slot (.dispose body)
  return ⟨some ⟨env,prior,slot,xs,late⟩,t⟩

/-- The actual async method starts executing now. It first awaits a
    primitive and returns a pending promise to DisposeResources. -/
def later (body : Nat) (env : Env) (s : State) (prior : Saved) (x : Entry)
    (xs : List Entry) (msg : Text) : Option Wave := do
  let ⟨true,.fail none⟩ ← capturedCode env s.world x | none
  guard (!x.ticket.wrapped)
  let (slot,t) := promise s
  let (small,u) := promise t
  let v ← settle u small (.fulfilled (.scalar (.number .posZero)))
  let w ← subscribe v small (.relay slot)
  pause body env prior xs slot (some msg) w

/-- The sync fallback has its own promise. In the direct branch, an
    ordinary throw is inline, but a normal return requires Await. -/
def startCall (env : Env) (s : State) (x : Entry) :
    Option (ResourceEffect.Jobs.Result × State) := do
  let async := x.source.body.code.async
  guard (!(async && x.ticket.wrapped))
  let (slot,t) := if async || x.ticket.wrapped then
    let (i,u) := promise s
    (some i,u)
  else (none,s)
  let (r,h) ← invoke env t.world x
  ResourceEffect.Jobs.react x.ticket.wrapped async slot r {t with world := h}

def Body.delayed : Body → Option Text
  | .afterZero msg => some msg
  | _ => none

def unwind (body : Nat) (env : Env) :
    List Entry → Saved → State → Option Wave
  | [],r,s => refuse body s r
  | x::xs,r,s => do
    match x.source.hint with
    | .sync =>
      let (prior,t) ← inline env r s.world x
      unwind body env xs prior {s with world := t}
    | .async =>
      match x.source.body.delayed with
      | some msg => later body env s r x xs msg
      | _ =>
        let (action,t) ← startCall env s x
        match action with
        | .inlineError e =>
          let (prior,u) := Resources.combine 39 r (.error e,t.world)
          unwind body env xs prior {t with world := u}
        | .waitFor slot => pause body env r xs slot none t

def launch (body : Nat) (s : State) (b : Block) :=
  unwind body b.frame.env b.items b.prior {s with world := b.frame.heap}

def awakened (slot : Nat) (msg : Text) (s : State) : Option State := do
  let (r,t) ← fire s (.relay slot)
  guard (r = .fulfilled (.scalar (.number .posZero)))
  let (e,h) ← ErmFailure.create t.world msg
  settle {t with world := h} slot (.rejected (.object e))

def resume (body : Nat) (c : Suspension) (s : State) : Option State := do
  let (r,t) ← fire s (.dispose body)
  guard (ErmClosed.outcome (t.jobs.lookup c.slot) = some r)
  let v ← unpack r
  let (prior,u) := Resources.combine 39 c.prior (v,t.world)
  let w ← unwind body c.env c.rest prior {t with world := u}
  guard w.resume.isNone
  return w.state

/-- At most one suspension occurs in this grammar. If the method
    itself awaited zero, the existing promise-adoption task runs after
    that await and before DisposeResources resumes. -/
def finish (adopt : Bool) (body : Nat) (c : Option Suspension) (s : State) : Option State := do
  match c with
  | none => pure s
  | some pending =>
    match pending.late with
    | none => resume body pending s
    | some msg =>
      let t ← awakened pending.slot msg s
      let u ← if adopt then ResourceQueue.step t else some t
      resume body pending u

end JsProof.Test262.ErmAbrupt
