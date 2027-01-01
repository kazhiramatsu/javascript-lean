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

/-- Array identities in this realm, including Array.prototype itself. -/
structure Slots where
  arrays : List Nat := []
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Heap := Objects.Heap Slots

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
  functionName : Values.Text
  arity : Nat
  deriving Repr, DecidableEq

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

def builtin (m : Module) (offset : Nat) := m.length + 1 + offset

def arrayProto (m : Module) := builtin m methodTable.length

def nativeAt (m : Module) (id : Nat) : Option (String × Method) :=
  if id ≤ m.length then none else entryAt methodTable (id - (m.length + 1))

/-- Reflection, typeof, getters and ordinary invocation share this classification. -/
def callableAt (m : Module) (id : Nat) : Option Callable :=
  match functionAt m id with
  | some d => some ⟨d.functionName,d.params.length⟩
  | none => (nativeAt m id).map fun p => ⟨(bytes p.1).map Char.toNat,1⟩

def methodFields (id : Nat) : List (String × Method) → List (Key × Objects.Descriptor)
  | [] => []
  | (name,_)::rest =>
    (key name,.data (.object id) true false true) :: methodFields (id+1) rest

def arrayObject (m : Module) : Objects.Object :=
  {prototype := some 0, properties := (Objects.Assign.lengthKey,Objects.Arrays.lengthDesc 0 true)
    :: methodFields (builtin m 0) methodTable}

def initialHeap (m : Module) : Heap :=
  { extra := { arrays := [arrayProto m] }
    nodes := ({} : Objects.Object) ::
      (List.replicate (m.length + methodTable.length) {prototype := some 0} ++ [arrayObject m]) }

end Module
end JsProof.Flow
