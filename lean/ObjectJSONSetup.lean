import ObjectJSONWriteLaws
import ObjectArraySearchWindow

/-! ECMA-262 (2026) §25.5.4. Select a replacer function or a
duplicate-free property list before converting the spacing argument.
Arrays are read from the live heap with a single length snapshot.
A box operation is allowed to fail or mutate that heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.JSONSetup
open Values (Text Number)
open Reviver (Action thenDo)
open JSONWrite (Filter Settings)

structure Ops (S : Type) where
  writer : JSONWrite.Ops S
  boxedKey : Heap S → ObjectId → Action S (Option Text)
  boxedSpace : Heap S → ObjectId → Action S Value

variable {S : Type}

def spaces (n : Number) : Nat := min 10 (ArraySearch.toLength (ArraySearch.truncate n))

def gap : Value → Text
  | .primitive (.number n) => List.replicate (spaces n) 32
  | .primitive (.text xs) => xs.take 10
  | _ => []

def width (ops : Ops S) (s : Heap S) : Value → Action S Text
  | .object i =>
    thenDo (ops.boxedSpace s i) fun v t => some (.normal (gap v),t)
  | v => some (.normal (gap v),s)

def item (ops : Ops S) (s : Heap S) : Value → Action S (Option Text)
  | .primitive (.number n) =>
    (ops.writer.number n).map fun key => (.normal (some key),s)
  | .primitive (.text key) => some (.normal (some key),s)
  | .object i => ops.boxedKey s i
  | _ => some (.normal none,s)

def has (seen : List Text) (key : Text) := seen.any fun k => decide (k = key)

def remember (seen : List Text) : Option Text → List Text
  | none => seen
  | some key => if has seen key then seen else seen ++ [key]

def readKeys (ops : Ops S) (i : ObjectId) :
    List Nat → List Text → Heap S → Action S Filter
  | [],seen,s => some (.normal (.list seen),s)
  | j::js,seen,s =>
    thenDo (ops.writer.getV s (.object i) (Reviver.index j)) fun v t =>
      thenDo (item ops t v) fun key u =>
        readKeys ops i js (remember seen key) u

def properties (ops : Ops S) (i : ObjectId) (array : Bool) (s : Heap S) : Action S Filter :=
  if array then
    thenDo (ops.writer.length s i) fun n t => readKeys ops i (List.range n) [] t
  else some (.normal .all,s)

def choose (ops : Ops S) (s : Heap S) : Value → Action S Filter
  | .object i =>
    if ops.writer.callable i then some (.normal (.call i),s)
    else thenDo (ops.writer.isArray s i) (properties ops i)
  | _ => some (.normal .all,s)

def plan (ops : Ops S) (s : Heap S) (replacer space : Value) : Action S Settings :=
  thenDo (choose ops s replacer) fun filter t =>
    thenDo (width ops t space) fun pad u =>
      some (.normal ⟨filter,pad⟩,u)

def run (ops : Ops S) (fuel proto : Nat) (s : Heap S) (value replacer space : Value) :
    Action S (Option Text) :=
  thenDo (plan ops s replacer space) fun cfg t =>
    JSONWrite.start ops.writer fuel cfg proto t value

end JsProof.Objects.JSONSetup
