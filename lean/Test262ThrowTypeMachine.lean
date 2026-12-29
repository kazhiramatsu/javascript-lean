import Test262ThrowTypeHeap

/-!
The receiver is the actual Function.prototype. Script bindings
hold immutable descriptor snapshots and an optional selected intrinsic.
A failed assertion records both observed values. Unsupported behavior
is represented by none and never by a failed assertion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ThrowType
open Values Objects

inductive Cell where
  | snapshot (d : Descriptor)
  | intrinsic (v : V)
  deriving Repr

abbrev Environment := List (String × Cell)

structure State where
  heap : Store
  helper : Bool
  strict : Bool
  registry : V
  env : Environment := []

def lookupCell (x : String) : Environment → Option Cell
  | [] => none
  | (y,v)::ys => if x = y then some v else lookupCell x ys

def State.read (s : State) (x : String) : Option Cell := lookupCell x s.env

def State.bind (s : State) (x : String) (v : Cell) : Option State := do
  guard (s.read x).isNone
  return {s with env := (x,v)::s.env}

def State.ready (s : State) (x : String) : Option Bool := do
  let .intrinsic v ← s.read x | none
  match v with
  | .object _ => return true
  | .primitive .undef => return false
  | _ => none

def Term.eval (s : State) : Term → Option V
  | .literal t => some (.primitive (.text t))
  | .binding x => do
    let .intrinsic v ← s.read x | none
    return v
  | .field x side checked => do
    let .snapshot d ← s.read x | none
    let i ← accessor side d
    guard (callable i)
    if checked then return .primitive (.text (ascii "function"))
    return .object i

inductive Event where
  | captured (k : Name) (d : Descriptor)
  | verified (k : Name) (restore : Bool)
  | compared (left right : V)
  | collected (v : V)
  | skipped
  | raised (k : Name) (op : Access)
  deriving Repr

def Event.holds : Event → Bool
  | .compared l r => Test262.Properties.same l r
  | _ => true

def compareTerms (s : State) (a b : Term) : Option Event := do
  let x ← a.eval s
  let y ← b.eval s
  return .compared x y

abbrev Action := Event × State

def step (s : State) : Command → Option Action
  | .capture x k => do
    let d ← snapshot s.heap k
    let t ← s.bind x (.snapshot d)
    return (.captured k d,t)
  | .verify k e c restore => do
    guard s.helper
    let h ← verify s.heap k e c restore
    return (.verified k restore,{s with heap := h})
  | .same a b => do
    return (← compareTerms s a b,s)
  | .unmapped x => do
    let i ← calleeGetter thrower
    let t ← s.bind x (.intrinsic (.object i))
    return (.collected (.object i),t)
  | .collect x _ => do
    guard s.helper
    let t ← s.bind x (.intrinsic s.registry)
    return (.collected s.registry,t)
  | .whenReady x a b => do
    if ← s.ready x then return (← compareTerms s a b,s)
    return (.skipped,s)
  | .access k op => do
    let h ← trial s.heap s.strict k op
    return (.raised k op,{s with heap := h})

inductive Output where
  | complete (events : List Event) (last : State)
  | failed (before : List Event) (failed : Event) (last : State)

def Output.prepend (e : Event) : Output → Output
  | .complete es t => .complete (e::es) t
  | .failed es evt t => .failed (e::es) evt t

def execute : State → List Command → Option Output
  | s,[] => some (.complete [] s)
  | s,c::cs => do
    let (e,t) ← step s c
    if e.holds then return (← execute t cs).prepend e
    return .failed [] e t

def Program.run (p : Program) (layout : Accessors) (helper strict available : Bool) :
    Option Output :=
  execute ⟨initial layout,helper,strict,selectEntry [target thrower available] .undef,[]⟩ p.commands

def success : Option Output → Bool
  | some (.complete ..) => true
  | _ => false

def failure : Option Output → Bool
  | some (.failed ..) => true
  | _ => false
end JsProof.Test262.ThrowType
