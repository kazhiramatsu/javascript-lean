import FlowRun
import FlowPrimitive
import ObjectAccess

/-!
Lexical bindings belong to invocation frames. Allocated objects outlive a
frame. Strict functions and accessors receive their exact receiver, even
when it is undefined. All object and function identities share one heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow

structure Cell where
  name : String
  value : Val
  mutable : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Frame := List Cell
abbrev Heap := Objects.Heap Unit

structure World where
  heap : Heap
  frames : List Frame := []
  receiver : Val := .undef
  deriving Repr, DecidableEq, Lean.ToExpr

/-- The caller saves its lexical environment but shares the object store. -/
inductive Request where
  | invoke (id : Nat) (receiver : Val) (args : List Val)
  | iterate (test : Expr) (body : Stmt) (update : Option Expr)
  deriving Repr, Lean.ToExpr

abbrev Reply := Exit Val
abbrev Action (A : Type) := Plan World Request Reply (Exit A)
abbrev Machine := System World Request Reply
abbrev Permission := Request → World → Prop

namespace Env

def params : List String → List Val → Frame
  | [], _ => []
  | x::xs, [] => ⟨x,.undef,true⟩ :: params xs []
  | x::xs, v::vs => ⟨x,v,true⟩ :: params xs vs

def find (name : String) : List Frame → Option Val
  | [] => none
  | frame :: rest =>
    match frame.find? (fun c => c.name == name) with
    | some cell => some cell.value
    | none => find name rest

def writeFrame (name : String) (v : Val) : Frame → Option (Exit Frame)
  | [] => none
  | cell :: rest =>
    if cell.name == name then
      if cell.mutable then some (.ok ({cell with value := v} :: rest))
      else some (.error .typeError)
    else (writeFrame name v rest).map fun r => r.map (cell :: ·)

def write (name : String) (v : Val) : List Frame → Option (Exit (List Frame))
  | [] => none
  | frame :: rest =>
    match writeFrame name v frame with
    | none => (write name v rest).map fun r => r.map (frame :: ·)
    | some r => some (r.map (· :: rest))

end Env

namespace Module

/-- Slot zero is the intrinsic Object.prototype. Slots 1 through the
number of declarations identify their function objects. -/
def entryAt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x::_, 0 => some x
  | _::xs, n+1 => entryAt xs n

def functionAt (m : Module) : Nat → Option Decl
  | 0 => none
  | n+1 => entryAt m n

def address (name : String) : Module → Nat → Option Nat
  | [], _ => none
  | d :: ds, i => if d.name == name then some i else address name ds (i+1)

def resolve (m : Module) (name : String) := address name m 1

def initial (m : Module) : World :=
  { heap := { extra := (), nodes := ({} : Objects.Object) :: m.map (fun _ => {prototype := some 0}) } }

def lookup (m : Module) (s : World) (x : String) : Option Val :=
  match Env.find x s.frames with
  | some v => some v
  | none => (resolve m x).map Objects.Value.object

def typeName (m : Module) : Val → String
  | .primitive .undef => "undefined"
  | .primitive .null => "object"
  | .primitive (.flag _) => "boolean"
  | .primitive (.number _) => "number"
  | .primitive (.big _) => "bigint"
  | .primitive (.text _) => "string"
  | .symbol _ => "symbol"
  | .object id => if (functionAt m id).isSome then "function" else "object"

def typeOf (m : Module) (v : Val) : Val := text ((bytes (typeName m v)).map Char.toNat)

end Module

namespace Act

variable {A B : Type}

def pure (a : A) : Action A := .done (.ok a)
def stop (e : Abrupt) : Action A := .done (.error e)

def bind (p : Action A) (k : A → Action B) : Action B :=
  p.bind fun
  | .ok a => k a
  | .error e => stop e

def lift (why : String) : Option (Exit A) → Action A
  | none => .blocked why
  | some r => .done r

def invoke (fn receiver : Val) (args : List Val) : Action Val :=
  match fn with
  | .object id => .send (.invoke id receiver args)
  | _ => stop .typeError

def localValue (m : Module) (x : String) : Action Val :=
  .read fun s =>
    match Module.lookup m s x with
    | some v => pure v
    | none => .blocked "unbound identifier"

def declare (mutable : Bool) (name : String) (v : Val) : Action Unit :=
  .read fun s =>
    match s.frames with
    | [] => .blocked "missing scope"
    | frame :: rest =>
      .write {s with frames := (⟨name,v,mutable⟩ :: frame) :: rest} (pure ())

def assignLocal (name : String) (v : Val) : Action Val :=
  .read fun s =>
    match Env.write name v s.frames with
    | none => .blocked "invalid assignment reference"
    | some (.error e) => stop e
    | some (.ok frames) => .write {s with frames} (pure v)

/-- Drop the block's own frame on every completion. Updating a variable
declared in an outer frame is observable after leaving the block. -/
def scope (bindings : Frame) (body : Action A) : Action A :=
  .read fun s =>
    .write {s with frames := bindings :: s.frames} (body.bind fun out =>
      .read fun t =>
        match t.frames with
        | [] => .blocked "unbalanced scopes"
        | _ :: outer => .write {t with frames := outer} (.done out))

/-- The argument evaluator may perform effects before control enters the
function. Its *post*-state is the one saved and restored here. -/
def enter (frame : Frame) (receiver : Val) (body : Action A) : Action A :=
  .read fun s =>
    .write ⟨s.heap,[frame],receiver⟩ (body.bind fun out =>
      .read fun t => .write {s with heap := t.heap} (.done out))

end Act
end JsProof.Flow
