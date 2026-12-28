import Test262IteratorBooleanSyntax

/-!
Boolean primitives are boxed in an isolated realm. The wrapper,
Boolean.prototype and Object.prototype have no length property.
ArraySpeciesCreate therefore receives a non-array and takes the
default ArrayCreate path. No getter, setter or callback body may run.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorBoolean
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open Assign (lengthKey)
open KeyedTable.Read (Reader take word datum)
open IteratorCopy.Read (endAssertion)
open IteratorCells (Memory State)
open IteratorCells.Read (value)

abbrev ResultValue := Outcome State V
def receiver (b : Bool) : V := .primitive (.flag b)
def callback : V := .object 3

def initial : Memory :=
  ⟨[{}, {prototype:=some 0}, Arrays.build (some 0) 0 [], {prototype:=some 0}],{}⟩

def wrap (b : Bool) : Memory :=
  let (_,h) := initial.allocate {prototype:=some 1}
  {h with extra:={h.extra with wrapped:=some (4,receiver b)}}

def fresh (b : Bool) : Memory := ((wrap b).allocate (Arrays.build (some 2) 0 [])).2

def box : Assign.Boxing State :=
  Assign.freshBox (fun v => match v with
    | .primitive (.flag _) => some 1
    | _ => none) (fun s i x => {s with wrapped:=some (i,x)})

def call : Calls State := fun _ _ _ h =>
  (.typeError,{h with extra:={h.extra with bad:=true}})

def convert (h : Memory) : V → Option (Outcome State ArraySearch.Offset)
  | .primitive .undef => some (.normal (ArraySearch.truncate .nan),h)
  | _ => none

def base := ArraySearch.ordinary call box convert

def species : ArraySpecies.Ops State where
  current := 0
  isArray h i := if h.extra.wrapped.map Prod.fst = some i then some (.normal false,h) else none
  get := base.get
  kind _ _ := .other
  fresh h n := ArrayFrom.arrayTarget 2 h (some n)
  construct _ _ _ := none

theorem boxed (b : Bool) :
    ArraySearch.toObject base initial (receiver b) = some (.normal 4,wrap b) ∧
    initial.node 4 = none ∧ (wrap b).node 4 = some {prototype:=some 1} ∧
    (wrap b).extra.wrapped = some (4,receiver b) := ⟨rfl,rfl,rfl,rfl⟩

theorem length_absent (b : Bool) :
    Get call (wrap b) 4 lengthKey (.object 4) (wrap b).nodes.length (.normal .undef,wrap b) :=
  get_iff.mpr rfl

theorem zero (b : Bool) :
    convert (wrap b) .undef = some (.normal (.natural 0),wrap b) ∧
    ArraySearch.toLength (.natural 0) = 0 := ⟨rfl,rfl⟩

theorem ordinary (b : Bool) (n : Nat) :
    ArraySpecies.create species (wrap b) 4 n =
      ArrayFrom.arrayTarget 2 (wrap b) (some n) :=
  ArraySpecies.non_array (ops:=species) (t:=wrap b) rfl n

theorem new_array (b : Bool) :
    ArraySpecies.create species (wrap b) 4 0 = some (.normal 5,fresh b) ∧
    (wrap b).node 5 = none ∧
    (fresh b).node 5 = some (Arrays.build (some 2) 0 []) ∧
    Indexed.read (fresh b) 5 lengthKey = some (ArrayFrom.index 0) :=
  ⟨rfl,rfl,rfl,rfl⟩
end JsProof.Test262.IteratorBoolean
