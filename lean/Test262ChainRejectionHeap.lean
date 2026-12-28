import Test262ChainAwaitHeap
import Test262AsyncEdgeComplete

/-! A member access on a promise returns the selected property before Await runs. Prototype writes are ordinary [[Set]] operations. The handles stored in c refer to the real promise objects. -/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 21000
set_option maxHeartbeats 3800000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ChainRejection
open GeneratorMeta (V key num ascii str)
open Objects (Object ObjectId Heap)
open Values (Datum)
open AsyncEdge (Op Driver Transition)
open ChainAwait (Store)

structure Program where
  init : Nat
  a : Datum
  d : Datum
  x : Nat
  xRead : String
  xExpected : Datum
  y : Nat
  yRead : String
  yExpected : Datum
  last : Nat
  e : Datum
  deriving Lean.ToExpr

def datum (n : Nat) := Datum.number (.ofNat n)

def initial : Store :=
  let fn : Object := {prototype := some 1}
  let proto : Object := {prototype := some 0, properties := [
    (key "constructor",.data (.object 3) true false true),
    (key "then",.data (.object 4) true false true)]}
  let ctor := {fn with properties := [
    (key "prototype",.data (.object 2) false false false),
    (key "resolve",.data (.object 5) true false true),
    (key "reject",.data (.object 6) true false true)]}
  ⟨[{}, {prototype := some 0},proto,ctor,fn,fn,fn,{prototype := some 0}],{}⟩

def optional (h : Store) (x : V) (field : String) :=
  ChainFlow.run ChainAwait.ops h (.value x) [.next true (.index (str field))]

theorem cut (h : Store) (field : String) : optional h .undef field = some (.normal .undef,h) := rfl

def read (h : Store) (id : ObjectId) (field : String) (v : V) : Option Unit :=
  guard ((ChainFlow.data h (.object id) (str field) (.object id)).map Prod.fst = some (.normal v))

def fresh (h : Store) (rejected : Bool) : Option (ObjectId × Store) := do
  read h 3 (if rejected then "reject" else "resolve") (.object (if rejected then 6 else 5))
  return h.allocate {prototype := some 2}

def basePromise (h : Store) (field : String) : Option (ObjectId × Store) := do
  let (id,t) ← fresh h false
  let u ← ChainFlow.writeNew t 7 (str field) (.object id)
  return (id,u)

/-- PromiseResolve may return the same promise object on this path.
Check the original constructor and the precise handle reached from c. -/
def subscribed (h : Store) (field : String) (id : ObjectId) : Option Store := do
  let (.normal (.object j),t) ← optional h (.object 7) field | none
  guard (j = id)
  read t j "constructor" (.object 3)
  return t

def putAndRead (h : Store) (name : String) (n : Nat) (rejected : Bool) (nameRead : String) :
    Option (ObjectId × Datum × Store) := do
  read h 3 "prototype" (.object 2)
  let u ← ChainFlow.writeNew h 2 (str name) (num n)
  let (id,t) ← fresh u rejected
  let (.normal (.primitive value),v) ← optional t (.object id) nameRead | none
  return (id,value,v)

theorem property {h name n rejected nameRead id value v}
    (ok : putAndRead h name n rejected nameRead = some (id,value,v)) :
    ∃ k u t, ChainFlow.keyOf (str name) = some k ∧
      (∀ calls, Objects.Set calls h 2 k (num n) (.object 2) h.nodes.length (.normal true,u)) ∧
      fresh u rejected = some (id,t) ∧
      ChainFlow.Runs ChainAwait.ops t (.value (.object id)) [.next true (.index (str nameRead))]
        (.normal (.primitive value),v) := by
  obtain ⟨_,_,r⟩ := AsyncEdge.bind_some ok
  obtain ⟨u,write,r⟩ := AsyncEdge.bind_some r
  obtain ⟨⟨i,t⟩,make,r⟩ := AsyncEdge.bind_some r
  obtain ⟨⟨result,w⟩,get,last⟩ := AsyncEdge.bind_some r
  obtain ⟨k,raw,_,set⟩ := ChainFlow.assigned write
  cases result with
  | normal x =>
    cases x <;> cases last
    exact ⟨k,_,_,raw,set,make,ChainFlow.run_iff.mp get⟩
  | _ => cases last

end JsProof.Test262.ChainRejection
