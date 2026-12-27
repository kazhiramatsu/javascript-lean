import ObjectEnumerateArray

/-!
Composition of internal operations with array creation. Each step of an
internal block is an Assign.Executes derivation. Allocation events carry the
list of values committed to the new array. An abrupt block has no successor.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Enumerate
open Values

variable {S : Type}

structure Ops (S : Type) where
  base : Assign.Ops S
  factory : Arrays.Factory S

inductive Event where
  | effect (e : Assign.Event)
  | array (items : List Value) (index : ObjectId)
  deriving Repr, Lean.ToExpr

structure Trace (S : Type) where
  result : Completion ObjectId
  heap : Heap S
  events : List Event
  deriving Repr, Lean.ToExpr

def Trace.prepend (xs : List Event) (t : Trace S) : Trace S := { t with events := xs ++ t.events }

inductive Phase where
  | finish (items : List Value)
  | pair (name value : Value) (next : ObjectId → Phase)
  | effects {A : Type} (p : Assign.Plan A) (next : A → Phase)

def runPhase (ops : Ops S) (h : Heap S) : Phase → Option (Trace S)
  | .finish xs => (create ops.factory h xs).map fun (i,t) => ⟨.normal i,t,[.array xs i]⟩
  | .pair name value next => do
    let (i,t) ← create ops.factory h [name,value]
    return (← runPhase ops t (next i)).prepend [.array [name,value] i]
  | .effects p next =>
    match p.run ops.base h with
    | none => none
    | some ⟨.typeError,t,es⟩ => some ⟨.typeError,t,es.map .effect⟩
    | some ⟨.throwValue e,t,es⟩ => some ⟨.throwValue e,t,es.map .effect⟩
    | some ⟨.normal x,t,es⟩ => (runPhase ops t (next x)).map (Trace.prepend (es.map .effect))

inductive Executes (ops : Ops S) : Heap S → Phase → Trace S → Prop where
  | finish : create ops.factory h xs = some (i,t) →
      Executes ops h (.finish xs) ⟨.normal i,t,[.array xs i]⟩
  | pair : create ops.factory h [name,v] = some (i,t) →
      Executes ops t (next i) out →
      Executes ops h (.pair name v next) (out.prepend [.array [name,v] i])
  | failed {A : Type} {p : Assign.Plan A} {next : A → Phase} :
      Assign.Executes ops.base h p ⟨.typeError,t,es⟩ →
      Executes ops h (.effects p next) ⟨.typeError,t,es.map .effect⟩
  | thrown {A : Type} {p : Assign.Plan A} {next : A → Phase} :
      Assign.Executes ops.base h p ⟨.throwValue e,t,es⟩ →
      Executes ops h (.effects p next) ⟨.throwValue e,t,es.map .effect⟩
  | step {A : Type} {x : A} {p : Assign.Plan A} {next : A → Phase} :
      Assign.Executes ops.base h p ⟨.normal x,t,es⟩ →
      Executes ops t (next x) out →
      Executes ops h (.effects p next) (out.prepend (es.map .effect))

variable {ops : Ops S} {h : Heap S} {code : Phase} {a b : Trace S}

theorem Executes.runs (steps : Executes ops h code a) : runPhase ops h code = some a := by
  induction steps with
  | finish ok => rw [runPhase,ok]; rfl
  | pair ok _ ih =>
    rw [runPhase,ok]
    dsimp only [Option.bind,Bind.bind]
    rw [ih]; rfl
  | failed run | thrown run => rw [runPhase,run.run]
  | step run _ ih => rw [runPhase,run.run];change Option.map _ _ = _;rw [ih];rfl

theorem phase_iff : runPhase ops h code = some a ↔ Executes ops h code a := by
  refine ⟨?_,Executes.runs⟩
  induction code generalizing h a with
  | finish xs =>
    rw [runPhase]
    intro hit
    obtain ⟨⟨i,t⟩,made,rfl⟩ := Assign.map_some hit
    exact .finish made
  | pair name value next ih =>
    rw [runPhase]
    intro hit
    obtain ⟨⟨i,t⟩,made,rest⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨out,steps,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    exact .pair made (ih i steps)
  | effects p next ih =>
    rw [runPhase]
    cases ran : p.run ops.base h with
    | none => intro eq; cases eq
    | some block =>
      obtain ⟨result,t,es⟩ := block
      cases result with
      | typeError => intro eq; cases eq; exact .failed (Assign.run_iff.mp ran)
      | throwValue _ => intro eq; cases eq; exact .thrown (Assign.run_iff.mp ran)
      | normal x =>
        intro hit
        obtain ⟨out,more,rfl⟩ := Assign.map_some hit
        exact .step (Assign.run_iff.mp ran) (ih x more)

theorem Executes.deterministic (left : Executes ops h code a) (right : Executes ops h code b) :
    a = b := Option.some.inj (left.runs.symm.trans right.runs)
end JsProof.Objects.Enumerate
