import Test262WithScopeResume

/-!
One deterministic transition per continuation or pending statement.
Unsupported paths and failed assertions cannot become catchable user
exceptions. A probe requires that the identifier itself is unresolved.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WithScope
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def enter (s : World) (k : Stack) (ctx : Context) (x : String) (b : Stmt) : Next := do
  let i ← s.object ctx x
  let _ ← s.ordinary i
  let next := {ctx with scopes := i::ctx.scopes}
  beginStmt (s.event (.enter i)) k next b

def assign (s : World) (k : Stack) (ctx : Context) (dest : Sink) (rhs : Right) : Next := do
  let ref ← s.target ctx dest
  let (v,t) ← s.evaluate ctx rhs
  deliver (← t.store v ref) k .normal

def observe (s : World) (k : Stack) (ctx : Context) (cond : Condition) : Next := do
  let (false,a,b) ← cond.run s ctx | none
  deliver (s.event (.check a b true (!cond.equal))) k .normal

def same (s : World) (k : Stack) (ctx : Context) (a b : Atom) : Next := do
  let x ← s.atom ctx a
  let y ← s.atom ctx b
  guard (decide (x = y))
  deliver (s.event (.check x y false true)) k .normal

def probe (s : World) (k : Stack) (ctx : Context) (x : String) : Next := do
  let r ← s.resolve x ctx.scopes
  guard r.owner.isNone
  deliver (s.event (.missing x)) k .normal

def dispatch (s : World) (k : Stack) (ctx : Context) : Stmt → Next
  | .skip | .declare _ | .declaration .. => deliver s k .normal
  | .seq a b => beginStmt s (.next ctx b::k) ctx a
  | .put dest rhs => assign s k ctx dest rhs
  | .closure dest body => do
    let ref ← s.target ctx dest
    let (i,t) := s.close ctx.scopes body
    deliver (← t.store (.object i) ref) k .normal
  | .call dest ctor x => namedCall s k ctx dest ctor x
  | .eager dest name body => do
    let ref ← s.target ctx dest
    let (i,t) := immediate s ctx name body
    activate t k ref i 0 false
  | .objectScope x body => enter s k ctx x body
  | .once body => beginStmt s (.once::k) ctx body
  | .each x y body => startLoop s k ctx x y body
  | .branch cond body => do
    let (take,_,_) ← cond.run s ctx
    if take then beginStmt s k ctx body else deliver s k .normal
  | .attempt body x handler => beginStmt s (.handler ctx x handler::k) ctx body
  | .stop => deliver s k .broken
  | .raise a => do deliver s k (.raised (← s.atom ctx a))
  | .leave a => do deliver s k (.returned (← s.atom ctx a))
  | .same a b => same s k ctx a b
  | .failIf test _ => observe s k ctx test
  | .probe x _ _ => probe s k ctx x

def step (m : Machine) : Next :=
  match m.control with
  | .signal exit => resume m.state exit m.stack
  | .run ctx b => dispatch m.state m.stack ctx b

def Machine.done (m : Machine) : Bool :=
  match m.control,m.stack with
  | .signal .normal,[] => true
  | _,_ => false

def execute : Nat → Machine → Option World
  | 0,m => if m.done then some m.state else none
  | n+1,m => if m.done then some m.state else do execute n (← step m)

inductive Step : Machine → Machine → Prop where
  | byRule : step m = some next → Step m next

inductive Ran : Machine → World → Prop where
  | finished (s : World) : Ran ⟨s,[],.signal .normal⟩ s
  | more : Step m n → Ran n s → Ran m s
end JsProof.Test262.WithScope
