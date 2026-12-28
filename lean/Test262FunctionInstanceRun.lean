import Test262FunctionInstanceFrame

/-! The expression determines its own receiver and argument before
OrdinaryHasInstance is evaluated. Each assertion consumes one actual
completion, threading its final heap even when an exception is caught. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.FunctionInstance
open Objects
open FunctionGate (proto methodId Literal)

inductive InputValue where
  | name (x : String)
  | constant (v : Literal)
  deriving Repr, Lean.ToExpr

def InputValue.eval (h : Store) : InputValue → Option (V × Store)
  | .constant v => some (literal h v)
  | .name x => do return (.object (← lookup h x),h)

inductive Expression where
  | direct (fn : Option String) (arg : InputValue)
  | borrowed (self arg : InputValue)
  deriving Repr, Lean.ToExpr

structure Invocation where
  self : V
  arg : V
  heap : Store

def evaluate (h : Store) : Expression → Option Invocation
  | .direct name arg => do
    let (i,t) ← match name with
      | some x => do pure (← lookup h x,h)
      | none => pure (factory h)
    guard (callable t i)
    let u ← resolves t i hook method
    let (v,s) ← arg.eval u
    return ⟨.object i,v,s⟩
  | .borrowed self arg => do
    let t ← resolves h proto hook method
    let u ← resolves t method (BoundInvocation.key "call") (methodId .call)
    let (ctor,w) ← self.eval u
    let (v,s) ← arg.eval w
    return ⟨ctor,v,s⟩

inductive Expected where
  | flag (value : Bool) | typeError | thrown
  deriving Repr, Lean.ToExpr

inductive Event where
  | setup (action : Instruction)
  | test (expr : Expression) (expected : Expected)
  deriving Repr, Lean.ToExpr

structure Program where
  events : List Event
  deriving Repr, Lean.ToExpr

def isError (t : Store) (i : ObjectId) : Bool :=
  (t.node i).any fun obj => obj.prototype == some errorProto

def accepts (want : Expected) (t : Store) : Objects.Completion Bool → Bool
  | .normal b => match want with
    | .flag v => b == v
    | _ => false
  | .typeError => match want with
    | .typeError => true
    | _ => false
  | .throwValue (.object i) => match want with
    | .thrown => isError t i
    | _ => false
  | _ => false

inductive Observes (t : Store) : Expected → Objects.Completion Bool → Prop where
  | returned : Observes t (.flag b) (.normal b)
  | failed : Observes t .typeError .typeError
  | caught : isError t i = true → Observes t .thrown (.throwValue (.object i))

theorem accepts_iff {w : Expected} {t : Store} {c} :
    accepts w t c = true ↔ Observes t w c := by
  constructor
  · intro ok
    cases c with
    | normal b =>
      cases w with
      | flag v => cases b <;> cases v <;> cases ok <;> exact .returned
      | _ => cases ok
    | typeError => cases w <;> cases ok; exact .failed
    | throwValue e =>
      cases e with
      | object i =>
        cases w with
        | thrown => exact .caught ok
        | _ => cases ok
      | _ => cases ok
  · intro proof
    cases proof with
    | @returned b => cases b <;> rfl
    | failed => rfl
    | caught yes => exact yes

def step (h : Store) : Event → Option Store
  | .setup action => prepare h action
  | .test expr expected => do
    let op ← evaluate h expr
    let (c,t) ← HasInstance.run ops op.heap op.self op.arg
    guard (accepts expected t c)
    return t

def Acts (h : Store) (e : Event) (t : Store) : Prop :=
  match e with
  | .setup action => prepare h action = some t
  | .test expr expected => ∃ op c, evaluate h expr = some op ∧
      HasInstance.ResultOf ops op.heap op.self op.arg (c,t) ∧ Observes t expected c

theorem step_iff {h t : Store} {e : Event} : step h e = some t ↔ Acts h e t := by
  cases e with
  | setup => exact Iff.rfl
  | test expr want =>
    rw [step,Acts]
    constructor
    · intro ok
      obtain ⟨op,ev,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨⟨c,u⟩,done,last⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨seen,eq⟩ := DescriptorScripts.guard_then.mp last
      cases eq
      exact ⟨op,c,ev,HasInstance.run_iff.mp done,accepts_iff.mp seen⟩
    · rintro ⟨op,c,ev,done,seen⟩
      rw [ev]
      change (HasInstance.run ops op.heap op.self op.arg).bind _ = _
      rw [HasInstance.run_iff.mpr done]
      exact DescriptorScripts.guard_then.mpr ⟨accepts_iff.mpr seen,rfl⟩

def run (h : Store) : List Event → Option Store
  | [] => some h
  | e :: rest => do run (← step h e) rest

inductive Sequence : Store → List Event → Store → Prop where
  | done : Sequence h [] h
  | next : Acts h e u → Sequence u rest t → Sequence h (e :: rest) t

theorem run_iff {h t : Store} {events : List Event} :
    run h events = some t ↔ Sequence h events t := by
  induction events generalizing h with
  | nil =>
    constructor
    · intro ok;cases ok;exact .done
    · intro done;cases done;rfl
  | cons e rest ih =>
    rw [run,Option.bind_eq_bind,Assign.bind_some_iff]
    constructor
    · rintro ⟨u,first,tail⟩
      exact .next (step_iff.mp first) (ih.mp tail)
    · intro done
      cases done with
      | next first tail => exact ⟨_,step_iff.mpr first,ih.mpr tail⟩

def observes : Event → Bool
  | .test .. => true
  | _ => false

def check (p : Program) := p.events.any observes && (run initial p.events).isSome

def Verified (p : Program) :=
  p.events.any observes = true ∧ ∃ t, Sequence initial p.events t

theorem check_iff {p : Program} : check p = true ↔ Verified p := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨obs,yes⟩
    cases ran : run initial p.events with
    | none => rw [ran] at yes;cases yes
    | some t => exact ⟨obs,t,run_iff.mp ran⟩
  · rintro ⟨obs,t,ran⟩
    rw [run_iff.mpr ran]
    exact ⟨obs,rfl⟩

end JsProof.Test262.FunctionInstance
