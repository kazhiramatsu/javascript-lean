import Test262ArrayHostRead

/-!
Use a fresh projected realm. Date, RegExp and SyntaxError have
ordinary indexed properties. The empty search-relevant prototype
projection keeps SyntaxError's distinct Error parent. Only literal
ASCII atom sequences are accepted as new RegExp patterns.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHost
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (eq3 returned)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open ArrayOrder.Read (post)
open IteratorCells.Id (numberProto objectCtor errorProto)
open ArrayDelete.Read (location)
open Defaults (Formal arity)
open ArraySearch (Method Ops Trail Request)
open ArraySearch.Gap (Replayed Plain)

def lastId := 25
def constructedParent := 26
def constructorId := 27

def methodRef : Method → ObjectId
  | .indexOf => methodId
  | .lastIndexOf => lastId
  | .includes => callId

def base (receiver : Object) : Memory :=
  let h := installed .forEach receiver plain plain
  let a := IteratorCells.arrayPrototype.put (key "indexOf") (.data (.object methodId) true false true)
  let a := a.put (key "lastIndexOf") (.data (.object lastId) true false true)
  let ctor := plain.put (key "prototype") (.data (.object root) false false false)
  let h := (h.setNode arrayProto a).setNode objectCtor ctor
  (h.allocate {prototype:=some functionProto}).2

def freshFn : Object := {prototype:=some functionProto}

def Construct.object (b : Construct) : Object :=
  let o : Object := {prototype:=some constructedParent}
  match b with
  | .regexp _ => o.put (key "lastIndex") (.data (num 0) true false false)
  | _ => o

def Construct.parent (b : Construct) : Object :=
  match b with
  | .syntaxError => {prototype:=some errorProto}
  | _ => plain

def Construct.supported : Construct → Bool
  | .epoch n => decide (Dates.Epoch.clip n = .finite n)
  | .regexp s => s.all (fun c => 97 ≤ c && c ≤ 122)
  | .syntaxError => true

def Construct.realm (b : Construct) : Memory :=
  let h := ((base plain).allocate b.parent).2
  (h.allocate (freshFn.put (key "prototype") (.data (.object constructedParent) false false false))).2

def Construct.create (b : Construct) : Option Memory := do
  guard b.supported
  guard (checkedField b.realm constructorId (key "prototype") (.object constructedParent))
  return b.realm.setNode source b.object

def indexed (h : Memory) (e : Entry) :=
  OrdinaryIndex.put IteratorCells.invoke h source e.1 (.primitive e.2)

def size (h : Memory) (n : Nat) := setValue h source lengthKey (num n)

def Construct.build (b : Construct) (first : Bool) (n : Nat) (e : Entry) : Option Memory := do
  let h ← b.create
  if first then indexed (← size h n) e else size (← indexed h e) n

variable {b : Construct} {h t : Memory} {n : Nat} {e : Entry}

theorem created (ok : b.create = some h) :
    b.supported = true ∧
    Get IteratorCells.invoke b.realm constructorId (key "prototype")
      (.object constructorId) b.realm.nodes.length (.normal (.object constructedParent),b.realm) ∧
    h.node source = some b.object ∧ h.node constructedParent = some b.parent := by
  obtain ⟨_,yes,rest⟩ := unpack ok
  obtain ⟨_,found,done⟩ := unpack rest
  cases done
  exact ⟨guarded yes,checked_get (guarded found),rfl,rfl⟩

theorem establish (ok : b.build true n e = some t) :
    ∃ first second, b.create = some first ∧
      Set IteratorCells.invoke first source lengthKey (num n) (.object source)
        first.nodes.length (.normal true,second) ∧
      OrdinaryIndex.Stored IteratorCells.invoke second source e.1 (.primitive e.2) t := by
  obtain ⟨_,init,rest⟩ := unpack ok
  obtain ⟨_,step,next⟩ := unpack rest
  exact ⟨_,_,init,assigned step,OrdinaryIndex.put_iff.mp next⟩

theorem establish_after (ok : b.build false n e = some t) :
    ∃ first second, b.create = some first ∧
      OrdinaryIndex.Stored IteratorCells.invoke first source e.1 (.primitive e.2) second ∧
      Set IteratorCells.invoke second source lengthKey (num n) (.object source)
        second.nodes.length (.normal true,t) := by
  obtain ⟨_,init,rest⟩ := unpack ok
  obtain ⟨_,step,next⟩ := unpack rest
  exact ⟨_,_,init,OrdinaryIndex.put_iff.mp step,assigned next⟩
end JsProof.Test262.ArrayHost
