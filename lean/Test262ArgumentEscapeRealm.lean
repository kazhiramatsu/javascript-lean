import Test262ArgumentEscapeBase
import ObjectRules

/-! The constructor prototype, constructor, iterator and thrower occupy
slots 1 through 4. The only reachable accessor in this projection is the
restricted callee. Accessor calls cannot produce a successful lookup or
write. The constructor always has an empty parameter list. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.ArgumentEscape
open Objects DescriptorScripts

open Values

def proto : ObjectId := 1
def markerKey := Key.string (Assignments.ascii "arguments")

def initial : Store :=
  let p := normalObject.put ArgumentProbes.constructorKey (.data (.object ArgumentProbes.fn) true false true)
  let f := normalObject.put prototypeKey (.data (.object proto) true false false)
  ⟨[{},p,f,normalObject,{ normalObject with extensible := false }],{}⟩

def calls : Calls State := fun _ _ _ h => (.typeError,h)

def read (h : Store) (i : ObjectId) (k : Key) : Option V :=
  match Objects.get calls h i k (.object i) h.nodes.length with
  | some (.normal x,_) => some x
  | _ => none

def readRef (h : Store) (i : ObjectId) (k : Key) : Option ObjectId :=
  match read h i k with
  | some (.object j) => some j
  | _ => none

def accepted : Option (Outcome State Bool) → Option Store
  | some (.normal true,t) => some t
  | _ => none

def write (h : Store) (i : ObjectId) (text : Text) : Option Store :=
  accepted (Objects.set calls h i markerKey (.primitive (.text text)) (.object i) h.nodes.length)

def remove (h : Store) (i index : Nat) :=
  accepted (Test262.Properties.delete h i (Assign.indexKey index))

structure Frame where
  self : ObjectId
  localId : ObjectId
  heap : Store

def create (strict : Bool) (h : Store) (p : ObjectId) (xs : List V) : Frame :=
  let (r,first) := h.allocate { prototype := some p }
  let (i,second) := first.allocate (ArgumentProbes.localObject strict xs)
  ⟨r,i,second⟩

def publish (m : Frame) (text : Text) : Option Store := do
  let f ← readRef m.heap m.self ArgumentProbes.constructorKey
  let p ← readRef m.heap f prototypeKey
  guard (decide (p ≠ m.localId))
  write m.heap p text

def returnLocal (m : Frame) (t : Store) : Outcome State V :=
  finishBase m.self (.normal (.object m.localId),t)

def construct (strict : Bool) (h : Store) (text : Text) (ns : List Nat) :
    Option (Outcome State V) := do
  let p ← readRef h ArgumentProbes.fn prototypeKey
  let m := create strict h p (values ns)
  let t ← publish m text
  return returnLocal m t

def observe (strict : Bool) (h : Store) (text : Text) (ns : List Nat) (k : Key) (n : Nat) :
    Option Store := do
  let (.normal (.object i),t) ← construct strict h text ns | none
  let x ← read t i k
  guard (strictEq x (num n))
  return t

def last (strict : Bool) (p : Construction) (h : Store) : Option Store := do
  let (.normal (.object i),t) ← construct strict h p.marker p.keptArgs | none
  let u ← remove t i p.deleted
  let x ← read u i (Assign.indexKey p.queried)
  guard (!strictEq x (num p.unexpected))
  return u

def Construction.run (p : Construction) (strict : Bool) : Option Store := do
  let h ← observe strict initial p.marker p.sizeArgs Assign.lengthKey p.expectedSize
  let t ← observe strict h p.marker p.readArgs (Assign.indexKey p.index) p.wanted
  last strict p t

end JsProof.Test262.ArgumentEscape
