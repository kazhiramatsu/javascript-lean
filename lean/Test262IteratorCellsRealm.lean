import Test262IteratorCellsRead

/-!
The source may be a literal, a plain object, a String primitive
or a freshly constructed ArrayBuffer. The latter has a byte count in
a slot, with no observable length or iterator on its pristine chain.
Keep wrappers, iterators, array destinations and thrown identities
disjoint. The only observable symbols are iterator and species.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorCells
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)

open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (small equal expected instanceOf)
open IteratorCopy.Read (endObject)
open IteratorMap.Read (copy aliasName)

namespace Id
def root := 0
def arrayProto := 1
def arrayCtor := 2
def stringProto := 3
def numberProto := 4
def bufferProto := 5
def objectCtor := 6
def iterProto := 7
def arrayIter := 8
def stringIter := 9
def next := 10
def throwFn := 11
def mapFn := 12
def species := 13
def errorProto := 14
def source := 15
def control := 16
def expected := 17
def global := 18
def repeated := 19
end Id

inductive Iterator where
  | array (cursor : Indexed.Cursor)
  | string (cursor : Strings.Iteration.Cursor)

structure State where
  active : Option (ObjectId × Iterator) := none
  wrapped : Option (ObjectId × V) := none
  destinations : List ObjectId := []
  byteLength : Option Nat := none
  error : Option ObjectId := none
  bad : Bool := false

abbrev Memory := Heap State
def plain : Object := {prototype:=some Id.root}
def layout : Indexed.Layout := ⟨Id.root,Id.arrayProto⟩

def literal (xs : Elements) :=
  Arrays.build (some Id.arrayProto) xs.length (xs.map fun v => v.map Value.primitive)

def fields (pairs : PropertiesList) : Object :=
  {plain with properties:=pairs.map fun p => (indexKey p.1,.fresh (.primitive p.2))}

def sized (n : Nat) (pairs : PropertiesList) :=
  (fields pairs).put lengthKey (.fresh (ArrayFrom.index n))

def Source.object : Source → Object
  | .array xs => literal xs
  | .text _ => IteratorCells.plain
  | .buffer _ => {prototype:=some Id.bufferProto}
  | .plain pairs => fields pairs

def Source.initial : Source → State
  | .buffer n => {byteLength:=some n}
  | _ => {}

def speciesKey := Key.symbol Symbols.Constant.species.id
def arrayPrototype :=
  let p := Arrays.build (some Id.root) 0 []
  let a := p.put iteratorKey (.data (.object Id.arrayIter) true false true)
  a.put (key "constructor") (.data (.object Id.arrayCtor) true false true)

def arrayConstructor :=
  let o := plain.put (key "prototype") (.data (.object Id.arrayProto) false false false)
  o.put speciesKey (.accessor (some Id.species) none false true)

def stringPrototype := plain.put iteratorKey (.data (.object Id.stringIter) true false true)
def iteratorPrototype := plain.put nextKey (.data (.object Id.next) true false true)

def realm (source control expected global repeated : Object) (state : State) : Memory :=
  ⟨[{},arrayPrototype,arrayConstructor,stringPrototype,plain,plain,plain,iteratorPrototype,plain,
    plain,plain,plain,plain,plain,plain,source,control,expected,global,repeated],state⟩

def direct (s : Source) : Memory := realm s.object plain plain plain plain s.initial

def initial : Program → Memory
  | .direct s .. => direct s
  | .failed xs => direct (.array xs)
  | .delete original xs n pairs _ => realm (sized n pairs) (literal original)
      (literal xs) plain plain {}
  | .boxed original n pairs _ => realm (sized n pairs) (literal original) plain plain plain {}
  | .missing n .. => realm (sized n []) plain plain plain (sized n []) {}

def prepare (p : Program) : Option Memory := do
  match p with
  | .delete _ _ _ _ i =>
    let (.normal true,t) ← Deletion.remove (initial p) Id.source (indexKey i) | none
    return t
  | _ => return initial p

def wrappers : Boxing.Realm State where
  objectPrototype := Id.root
  wrapperPrototype
    | .primitive (.text _) => some Id.stringProto
    | .primitive (.number _) => some Id.numberProto
    | _ => none
  remember x i v := {x with wrapped:=some (i,v)}

def box := Assign.freshBox wrappers.wrapperPrototype wrappers.remember

theorem literal_ok {xs : Elements} (small : xs.length ≤ Arrays.maxLength) :
    Arrays.literal (some Id.arrayProto) (xs.map fun v => v.map Value.primitive)
      = some (literal xs) := by
  rw [Arrays.literal,List.length_map,ite_eq_left small]
  rfl

theorem buffer (n : Nat) :
    let h := direct (.buffer n)
    h.extra.byteLength = some n ∧ Indexed.read h Id.source lengthKey = some .undef ∧
      Indexed.read h Id.source iteratorKey = some .undef := ⟨rfl,rfl,rfl⟩

theorem deleted {ys xs n pairs i t} (ok : prepare (.delete ys xs n pairs i) = some t) :
    Deletion.Removed (initial (.delete ys xs n pairs i)) Id.source (indexKey i) (.normal true,t) := by
  obtain ⟨⟨out,_⟩,hit,rest⟩ := unpack ok
  cases out with
  | normal removed => cases removed <;> cases rest; exact Deletion.remove_iff.mp hit
  | _ => cases rest
end JsProof.Test262.IteratorCells
