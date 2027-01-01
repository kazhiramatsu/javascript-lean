import FlowPrimitive
import ObjectAccess
import ObjectArrayCreate
import ObjectArrayCallbackPlan

/-!
One address space for user declarations, callable intrinsics, Array.prototype
and subsequently allocated objects. The array tag is an internal slot.
It cannot be forged by writing a length or changing an object's prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow
open Objects.ArrayCallback (Method)

/-- A binding starts in its local frame. On capture a writable binding
moves once into the shared store. A captured binding never carries a
second copy of the current value. -/
inductive Place where
  | direct (v : Val)
  | shared (index : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

instance : Coe Val Place := ⟨Place.direct⟩

structure Cell where
  name : String
  place : Place
  mutable : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Frame := List Cell

namespace Brand

/-- Each evaluation of a class allocates a fresh constructor. Its identity
distinguishes private names even when two definitions have the same text. -/
structure Address where
  receiver : Nat
  owner : Nat
  label : String
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Slot where
  | field (value : Val)
  | method (fn : Nat)
  | accessor (getter setter : Option Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

end Brand

inductive ClassKey where
  | publicKey (name : Key)
  | hidden (label : String)
  | block
  deriving Repr, Lean.ToExpr

/-- Keys are evaluated once when defining the class. Initializer code
runs later with its own receiver and the defining lexical environment. -/
structure ClassData where
  prototype : Nat
  derived : Bool
  automatic : Bool
  fields : List (ClassKey × Expr)
  statics : List (ClassKey × Expr)
  methods : List (String × Brand.Slot) := []
  staticMethods : List (String × Brand.Slot) := []
  deriving Repr, Lean.ToExpr

inductive ClosureMode where
  | lexical
  | ordinary
  | method (home : Nat)
  | classCtor (data : ClassData)
  | revoker (proxy : Nat)
  | proxyCall (proxy : Nat) (canConstruct : Bool)
  deriving Repr, Lean.ToExpr

structure Closure where
  params : List String
  body : List Stmt
  name : Option Values.Text
  receiver : Val
  frames : List Frame
  mode : ClosureMode := .lexical
  deriving Repr, Lean.ToExpr

def Closure.classData (fn : Closure) : Option ClassData :=
  match fn.mode with
  | .classCtor data => some data
  | _ => none

/-- A valid slot can still be uninitialized. This is different from a
slot initialized to the value undefined or a dangling location. -/
abbrev CellStore := List (Option Val)

/-- A bound function's internal call target and argument prefix are
independent of its mutable property descriptors. The original label
marks an initialized function surface even if its name is deleted. -/
structure BoundFunction where
  target : Nat
  receiver : Val
  args : List Val
  label : Values.Text
  deriving Repr, Lean.ToExpr

namespace Proxy

/-- A live cell keeps the target and handler together. Revocation
discards both identities. A method already in progress keeps its copy. -/
structure Pair where
  target : Nat
  handler : Nat
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Link where
  | ordinary
  | revoked
  | live (pair : Pair)
  deriving Repr, DecidableEq, Lean.ToExpr

def lookup (i : Nat) : List (Nat × Option Pair) → Link
  | [] => .ordinary
  | (j,p) :: rest =>
    if i = j then match p with
      | none => .revoked
      | some a => .live a
    else lookup i rest

end Proxy

/-- Array brands, function bodies and shared binding cells are internal.
Only object allocation chooses a new function identity. -/
structure Slots where
  arrays : List Nat := []
  closures : List (Nat × Closure) := []
  cells : CellStore := []
  bound : List (Nat × BoundFunction) := []
  privateSlots : List (Brand.Address × Brand.Slot) := []
  proxies : List (Nat × Option Proxy.Pair) := []
  -- The flag distinguishes engine-created exceptions with opaque messages.
  errors : List (Nat × Bool) := []
  deriving Repr, Lean.ToExpr

abbrev Heap := Objects.Heap Slots

def Proxy.link (h : Heap) (i : Nat) := lookup i h.extra.proxies

def errorAt (h : Heap) (i : Nat) : Option Bool :=
  h.extra.errors.lookup i

def Proxy.linked (h : Heap) (i : Nat) : Bool :=
  match link h i with
  | .ordinary => false
  | _ => true

/-- These objects need internal methods before observing their surface.
Only a genuine proxy has a handler. Error brands never install a trap. -/
def Proxy.exotic (h : Heap) (i : Nat) : Bool :=
  linked h i || (errorAt h i).isSome

def diagnostics (h : Heap) (i : Nat) (k : Key) : Bool :=
  match errorAt h i with
  | none => false
  | some implicitMessage => k == key "stack" || (implicitMessage && k == key "message")

def Slots.findClosure (i : Nat) : List (Nat × Closure) → Option Closure
  | [] => none
  | (j,fn) :: rest => if i = j then some fn else findClosure i rest

def closureAt (h : Heap) (i : Nat) : Option Closure :=
  Slots.findClosure i h.extra.closures

def Slots.findBound (i : Nat) : List (Nat × BoundFunction) → Option BoundFunction
  | [] => none
  | (j,fn) :: rest => if i = j then some fn else findBound i rest

def boundAt (h : Heap) (i : Nat) : Option BoundFunction :=
  Slots.findBound i h.extra.bound

def isArray (h : Heap) (i : Nat) : Bool := h.extra.arrays.contains i

/-- An imported function keeps its source name when bound under an alias.
The linker uses a colon to separate two names whose source grammars both
exclude that character. It never becomes part of Function.prototype.name. -/
def Decl.functionName (d : Decl) : Values.Text :=
  let name := (bytes d.name).map Char.toNat
  match name.dropWhile (· != 58) with
  | [] => name
  | _ :: base => base

structure Callable where
  functionName : Option Values.Text
  arity : Nat
  deriving Repr, DecidableEq

def Closure.prototype (id : Nat) : Objects.Object :=
  {prototype := some 0, properties :=
    [(key "constructor",.data (.object id) true false true)]}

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

def methodTable : List (String × Method) :=
  [("map",.map), ("filter",.filter), ("every",.every), ("some",.someOf),
   ("forEach",.forEach), ("find",.find), ("findIndex",.findIndex),
   ("findLast",.findLast), ("findLastIndex",.findLastIndex),
   ("reduce",.reduce), ("reduceRight",.reduceRight)]

inductive Native where
  | array (method : Method)
  | call | apply | bind | functionProto | hasInstance | isError | errorString | objectString | objectValue
  | error (kind : ErrorKind)
  deriving Repr, DecidableEq

def Native.arity : Native → Nat
  | .functionProto | .errorString | .objectString | .objectValue => 0
  | .apply => 2
  | _ => 1

def asNative (p : String × Method) : String × Native := (p.1,.array p.2)

def functionTable : List (String × Native) := [("call",.call),("apply",.apply),("bind",.bind),
  ("",.functionProto),("[Symbol.hasInstance]",.hasInstance),
  ("toString",.errorString),("isError",.isError),
  ("toString",.objectString),("valueOf",.objectValue)]

def nativeTable := methodTable.map asNative ++ functionTable ++
  ErrorKind.all.map (fun k => (k.label,Native.error k))

def builtin (m : Module) (offset : Nat) := m.length + 1 + offset

/-- Function.prototype is callable and has no [[Construct]]. Its
standard descriptors are virtual, like those of the other intrinsics. -/
def functionProto (m : Module) := builtin m (methodTable.length + 3)

def instanceMethod (m : Module) := builtin m (methodTable.length + 4)

def functionMethod (m : Module) (k : Key) : Option Nat :=
  if k = key "call" then some (builtin m methodTable.length)
  else if k = key "apply" then some (builtin m (methodTable.length + 1))
  else if k = key "bind" then some (builtin m (methodTable.length + 2))
  else if k = hasInstanceKey then some (instanceMethod m)
  else none

/-- Each declaration has one writable, non-configurable prototype.
These objects follow native methods. Their own constructor property
points back to the stable module address. -/
def prototypeBase (m : Module) := m.length + nativeTable.length + 1

def errorId (m : Module) (kind : ErrorKind) :=
  builtin m (methodTable.length + functionTable.length + kind.offset)

def errorString (m : Module) := builtin m (methodTable.length + 5)

def isErrorMethod (m : Module) := builtin m (methodTable.length + 6)

def objectMethod (m : Module) (k : Key) : Option Nat :=
  if k = key "toString" then some (builtin m (methodTable.length + 7))
  else if k = key "valueOf" then some (builtin m (methodTable.length + 8))
  else none

def errorProto (m : Module) (kind : ErrorKind) :=
  m.length + nativeTable.length + m.length + 1 + kind.offset

def errorFunction (m : Module) (k : ErrorKind) : Objects.Object :=
  {prototype := some (if k = .base then 0 else errorId m .base)
   properties := [(key "prototype",.data (.object (errorProto m k)) false false false)] ++
     if k = .base then [(key "isError",.data (.object (isErrorMethod m)) true false true)] else []}

def errorPrototype (m : Module) (k : ErrorKind) : Objects.Object :=
  {prototype := some (if k = .base then 0 else errorProto m .base)
   properties := [(key "constructor",.data (.object (errorId m k)) true false true),
                  (key "name",.data (text ((bytes k.label).map Char.toNat)) true false true),
                  (key "message",.data (text []) true false true)] ++
     if k = .base then [(key "toString",.data (.object (errorString m)) true false true)] else []}

def arrayProto (m : Module) :=
  m.length + nativeTable.length + m.length + 1 + ErrorKind.all.length

def fixedValue (m : Module) : Fixed → Val
  | .symbol w => keyValue w.identity
  | .numeric p => .primitive (.number p.value)
  | .objectPrototype => .object 0
  | .arrayPrototype => .object (arrayProto m)

def functionObject (prototypeId : Nat) : Objects.Object :=
  {prototype := some 0, properties :=
    [(key "prototype",.data (.object prototypeId) true false false)]}

def sequence (make : Nat → Objects.Object) : Nat → Nat → List Objects.Object
  | _, 0 => []
  | i, n+1 => make i :: sequence make (i+1) n

def registry (m : Module) : List Objects.Object :=
  sequence functionObject (prototypeBase m) m.length ++
  List.replicate (methodTable.length + functionTable.length) {prototype := some 0} ++
  ErrorKind.all.map (errorFunction m) ++
  sequence Closure.prototype 1 m.length ++ ErrorKind.all.map (errorPrototype m)

def nativeAt (m : Module) (id : Nat) : Option (String × Native) :=
  if id ≤ m.length then none else entryAt nativeTable (id - (m.length + 1))

/-- The static function registry is independent of the dynamic heap. -/
def callableAt (m : Module) (id : Nat) : Option Callable :=
  match functionAt m id with
  | some d => some ⟨some d.functionName,d.params.length⟩
  | none => (nativeAt m id).map fun p => ⟨some ((bytes p.1).map Char.toNat),p.2.arity⟩

/-- All operations that inspect callability use the heap at the point
of the check. Static functions retain their original identities. -/
def callableIn (m : Module) (h : Heap) (id : Nat) : Option Callable :=
  match callableAt m id with
  | some f => some f
  | none => ((closureAt h id).map fun c => (⟨c.name,c.params.length⟩ : Callable)).orElse
      fun _ => (boundAt h id).map fun b => ⟨some b.label,0⟩

/-- Bound functions and heap closures with a known inferred name have
a complete set of own descriptors. Static functions retain their opaque surface. -/
def opaqueFunction (m : Module) (h : Heap) (id : Nat) : Bool :=
  match callableIn m h id with
  | none => false
  | some fn => (callableAt m id).isSome || fn.functionName.isNone

theorem static_callable {m h i} (known : (callableAt m i).isSome = true) :
    (callableIn m h i).isSome = true := by
  unfold callableIn
  cases found : callableAt m i with
  | none => rw [found] at known; cases known
  | some => rfl

def methodFields (id : Nat) : List (String × Method) → List (Key × Objects.Descriptor)
  | [] => []
  | (name,_)::rest =>
    (key name,.data (.object id) true false true) :: methodFields (id+1) rest

def arrayObject (m : Module) : Objects.Object :=
  {prototype := some 0, properties := (Objects.Assign.lengthKey,Objects.Arrays.lengthDesc 0 true)
    :: methodFields (builtin m 0) methodTable}

def initialHeap (m : Module) : Heap :=
  { extra := { arrays := [arrayProto m] }
    nodes := ({} : Objects.Object) :: (registry m ++ [arrayObject m]) }

end Module
end JsProof.Flow
