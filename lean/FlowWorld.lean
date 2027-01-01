import FlowRun
import FlowRealm

/-!
Lexical bindings belong to invocation frames. Allocated objects outlive a
frame. Strict functions and accessors receive their exact receiver, even
when it is undefined. All object and function identities share one heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow

structure World where
  heap : Heap
  frames : List Frame := []
  receiver : Val := .undef
  deriving Repr, Lean.ToExpr

/-- A proxy request re-enters the same machine for handler access,
traps and forwarding. Strict writes throw when the internal result is
false. Reflective writes expose that Boolean to their caller. -/
inductive Intercept where
  | read (k : Key) (receiver : Val)
  | write (k : Key) (value receiver : Val) (strict : Bool)
  | remove (k : Key) (strict : Bool)
  | receiver (k : Key) (value : Val) (strict : Bool)
  | prototype
  | setPrototype (proto : Option Nat) (strict : Bool)
  | extensible
  | prevent (strict : Bool)
  | has (k : Key)
  deriving Repr, Lean.ToExpr

/-- The caller saves its lexical environment but shares the object store. -/
inductive Request where
  | invoke (id : Nat) (receiver : Val) (args : List Val)
  | intercept (id : Nat) (op : Intercept)
  | instanceCheck (ctor : Nat) (subject : Val)
  | instanceStep (current target : Nat)
  | enterNew (id fresh newTarget : Nat) (args : List Val)
  | derived (id newTarget : Nat) (args : List Val)
  | fields (id receiver : Nat) (staticSide : Bool)
  | iterate (test : Expr) (body : Stmt) (update : Option Expr)
  deriving Repr, Lean.ToExpr

abbrev Reply := Exit Val
abbrev Action (A : Type) := Plan World Request Reply (Exit A)
abbrev Machine := System World Request Reply
abbrev Permission := Request → World → Prop

namespace Env

/-- Internal lexical slot. A dot cannot occur in a source identifier.
An arrow captures the slot, whereas a nested ordinary function masks it. -/
def functionFrame (target home : Val) : Frame :=
  [⟨"new.target",.direct target,false⟩,⟨"super.",.direct home,false⟩,
   ⟨"this.",.direct .undef,false⟩]

def targetFrame (v : Val) : Frame := functionFrame v .undef

/-- A method captures the identity of its home object. Its prototype is
looked up later, each time a super reference is evaluated. -/
def methodFrame (home : Nat) : Frame :=
  functionFrame .undef (.object home)

/-- The derived constructor's this binding is a shared lexical cell.
An arrow can escape with a reference to this cell before super runs. -/
def derivedFrame (id home target location : Nat) : Frame :=
  [⟨"this.",.shared location,false⟩,⟨"super()",.direct (.object id),false⟩,
   ⟨"new.target",.direct (.object target),false⟩,⟨"super.",.direct (.object home),false⟩]

def params : List String → List Val → Frame
  | [], _ => []
  | x::xs, [] => ⟨x,.direct .undef,true⟩ :: params xs []
  | x::xs, v::vs => ⟨x,v,true⟩ :: params xs vs

def find (name : String) : List Frame → Option Cell
  | [] => none
  | frame :: rest =>
    match frame.find? (fun c => c.name == name) with
    | some cell => some cell
    | none => find name rest

def thisSlot (fs : List Frame) : Option Nat :=
  match find "this." fs with
  | some ⟨_,.shared i,false⟩ => some i
  | _ => none

def current (s : World) : Option Reply :=
  match thisSlot s.frames with
  | none => some (.ok s.receiver)
  | some i =>
    match Module.entryAt s.heap.extra.cells i with
    | some none => some (.error .referenceError)
    | some (some v) => some (.ok v)
    | none => none

def read (cells : CellStore) : Place → Option (Option Val)
  | .direct v => some (some v)
  | .shared i => Module.entryAt cells i

/-- Return the location of a captured binding separately. In that case the
shared write occurs exactly once, after resolution in the nearest frame. -/
def writeFrame (name : String) (v : Val) : Frame → Option (Exit (Frame × Option Nat))
  | [] => none
  | cell :: rest =>
    if cell.name == name then
      if !cell.mutable then some (.error .typeError)
      else match cell.place with
        | .direct _ => some (.ok ({cell with place := .direct v} :: rest, none))
        | .shared i => some (.ok (cell :: rest, some i))
    else (writeFrame name v rest).map fun r => r.map fun (tail,id) => (cell :: tail,id)

def write (name : String) (v : Val) : List Frame → Option (Exit (List Frame × Option Nat))
  | [] => none
  | frame :: rest =>
    match writeFrame name v frame with
    | none => (write name v rest).map fun r => r.map fun (fs,id) => (frame :: fs,id)
    | some r => some (r.map fun (f,id) => (f :: rest,id))

/-- Evaluate an assignment's RHS before checking an uninitialized
location. The read of a compound assignment still precedes the RHS. -/
def assignment (s : World) (name : String) (v : Val) : Option (Exit (List Frame × Option Nat)) :=
  match find name s.frames with
  | none => none
  | some c =>
    match read s.heap.extra.cells c.place with
    | none => none
    | some none => some (.error .referenceError)
    | some (some _) => write name v s.frames

def replaceCell (h : Heap) (i : Nat) (v : Val) : Heap :=
  {h with extra := {h.extra with cells := h.extra.cells.set i (some v)}}

end Env

namespace Module

def address (name : String) : Module → Nat → Option Nat
  | [], _ => none
  | d :: ds, i => if d.name == name then some i else address name ds (i+1)

def resolve (m : Module) (name : String) := address name m 1

def initial (m : Module) : World := { heap := initialHeap m }

def reference (m : Module) (s : World) (x : String) : Option (Option Val) :=
  match Env.find x s.frames with
  | some c => Env.read s.heap.extra.cells c.place
  | none =>
    let i := (resolve m x).orElse fun _ => (ErrorKind.named x).map (errorId m)
    match i with
    | some id => some (some (.object id))
    | none => (immutableGlobal x).map some

def lookup (m : Module) (s : World) (x : String) : Option Val :=
  (reference m s x).join

theorem lookup_iff {m s x v} :
    lookup m s x = some v ↔ reference m s x = some (some v) := by
  unfold lookup
  cases reference m s x with
  | none => simp
  | some val => cases val <;> simp

def typeName (m : Module) (h : Heap) : Val → String
  | .primitive .undef => "undefined"
  | .primitive .null => "object"
  | .primitive (.flag _) => "boolean"
  | .primitive (.number _) => "number"
  | .primitive (.big _) => "bigint"
  | .primitive (.text _) => "string"
  | .symbol _ => "symbol"
  | .object id => if (callableIn m h id).isSome then "function" else "object"

def typeOf (m : Module) (h : Heap) (v : Val) : Val := text ((bytes (typeName m h v)).map Char.toNat)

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

def thisValue : Action Val :=
  .read fun s => lift "dangling this binding" (Env.current s)

def newTarget : Action Val :=
  .read fun s =>
    match Env.find "new.target" s.frames with
    | some ⟨_,.direct v,false⟩ => pure v
    | none => pure .undef
    | _ => .blocked "invalid new.target slot"

def localValue (m : Module) (x : String) : Action Val :=
  .read fun s =>
    match Module.reference m s x with
    | some (some v) => pure v
    | some none => stop .referenceError
    | none => .blocked "unbound identifier"

def reserve (mutable : Bool) (name : String) : Action Unit :=
  .read fun s =>
    match s.frames with
    | [] => .blocked "missing lexical scope"
    | frame :: rest =>
      let vs := s.heap.extra.cells
      let h := {s.heap with extra := {s.heap.extra with cells := vs ++ [none]}}
      let c : Cell := ⟨name,.shared vs.length,mutable⟩
      .write {s with heap := h,frames := (c :: frame) :: rest} (pure ())

def initLexical (name : String) (v : Val) : Action Unit :=
  .read fun s =>
    match s.frames with
    | [] => .blocked "missing lexical scope"
    | frame :: _ =>
      match frame.find? (fun c => c.name == name) with
      | some ⟨_,.shared i,_⟩ =>
        match Module.entryAt s.heap.extra.cells i with
        | some none => .write {s with heap := Env.replaceCell s.heap i v} (pure ())
        | _ => .blocked "invalid lexical initialization"
      | _ => .blocked "missing lexical location"

def declare (mutable : Bool) (name : String) (v : Val) : Action Unit :=
  .read fun s =>
    match s.frames with
    | [] => .blocked "missing scope"
    | frame :: rest =>
      .write {s with frames := (⟨name,v,mutable⟩ :: frame) :: rest} (pure ())

def assignLocal (name : String) (v : Val) : Action Val :=
  .read fun s =>
    match Env.assignment s name v with
    | none =>
      if (Env.find name s.frames).isNone && (immutableGlobal name).isSome then stop .typeError
      else .blocked "invalid assignment reference"
    | some (.error e) => stop e
    | some (.ok (frames,none)) => .write {s with frames} (pure v)
    | some (.ok (frames,some i)) =>
      if i < s.heap.extra.cells.length then
        .write {s with frames, heap := Env.replaceCell s.heap i v} (pure v)
      else .blocked "dangling captured binding"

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
