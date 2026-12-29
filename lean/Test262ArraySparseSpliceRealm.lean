import Test262ArraySparseSpliceRead
import Test262ArraySparseProxyLog
import ObjectArraySpeciesTrace

/-!
Two distinct proxy targets and handlers. The species holder is an
ordinary object installed by assigning to array.constructor. Its custom
constructor reads its prototype, allocates a fresh unused receiver, records
its argument and returns the already constructed second proxy.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySparseSplice
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises same finish)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open ArrayReserve (Size)
open ArraySparseExit (State Memory src handler proxy invoke plain trapStart enforce)
open ArraySparseProxy (Trap mark)
open ArraySparseExit (functionId functionProto callId arrayProto ctor stopProto throwAt sees Reads seen)
open ArraySpecies (ctorKey speciesKey)

def holder := 4
def custom := 5
def customProto := 7
def getId := trapStart
def hasId := trapStart+1
def defineId := trapStart+2
def output := trapStart+3
def resultProxy := trapStart+4
def resultHandler := trapStart+5
def arrayCtor := trapStart+6

def function : Object := {plain with prototype := some functionProto}

def source (p : Program) : Object :=
  Arrays.build (some arrayProto) 3
    [some (.primitive (.text p.first)),none,some (.primitive (.text p.last))]

def outputArray := Arrays.build (some arrayProto) 0 []
def stop := plain.put (key "constructor") (.data (.object ctor) true false true)
def holderObject := plain.put speciesKey (.fresh (.object custom))
def sourceHooks := (plain.put (key "get") (.fresh (.object getId))).put (key "has")
  (.fresh (.object hasId))
def resultHooks := plain.put (key "defineProperty") (.fresh (.object defineId))
def parent := ((Arrays.build (some ArraySparseExit.root) 0 []).put ctorKey
  (.data (.object arrayCtor) true false true)).put (key "splice")
    (.data (.object functionId) true false true)

def initial (p : Program) : Memory :=
  let f := plain.put (key "call") (.data (.object callId) true false true)
  let c := function.put (key "prototype") (.data (.object stopProto) true false false)
  let mk := function.put (key "prototype") (.data (.object customProto) true false false)
  ⟨[{},source p,plain,sourceHooks,holderObject,mk,stop,plain,c,function,parent,function,f,
    function,function,function,outputArray,plain,resultHooks,function],
    {receiver:=proxy}⟩

def branded (_ : Memory) (i : Nat) :=
  decide (i = src ∨ i = output ∨ i = arrayProto)

def init (p : Program) : Option Memory := do
  let (.normal (),h) ← Arrays.Forward.set branded Proxies.inert (initial p) src
    ctorKey (.object holder) | none
  guard (sees h src ctorKey (.object holder))
  guard (sees h arrayProto (key "splice") (.object functionId))
  guard (sees h functionId (key "call") (.object callId))
  return h

structure Ready (p : Program) (h : Memory) : Prop where
  assigned : Arrays.Forward.set branded Proxies.inert (initial p) src ctorKey (.object holder) =
    some (.normal (),h)
  installed : Reads h src ctorKey (.object holder)
  method : Reads h arrayProto (key "splice") (.object functionId)
  call : Reads h functionId (key "call") (.object callId)

theorem ready {p h} (ok : init p = some h) : Ready p h := by
  obtain ⟨⟨out,u⟩,put,tail⟩ := unpack ok
  cases out with
  | normal token =>
    cases token
    obtain ⟨_,a,tail⟩ := unpack tail
    obtain ⟨_,b,tail⟩ := unpack tail
    obtain ⟨_,c,eq⟩ := unpack tail
    cases eq
    exact ⟨put,seen (guarded a),seen (guarded b),seen (guarded c)⟩
  | _ => cases tail

def recorded (h : Memory) (n : Nat) :=
  let t := (h.allocate {prototype:=some customProto}).2
  {t with extra:={t.extra with length:=some n}}

def make (h : Memory) (f n : Nat) : Option (Outcome State ObjectId) := do
  guard (decide (f = custom ∧ h.extra.length = none ∧ n ≤ ArraySearch.limit))
  guard (sees h f (key "prototype") (.object customProto))
  return (.normal resultProxy,recorded h n)

theorem made {h f n i t} (ok : make h f n = some (.normal i,t)) :
    f = custom ∧ h.extra.length = none ∧ n ≤ ArraySearch.limit ∧
    Reads h f (key "prototype") (.object customProto) ∧
    i = resultProxy ∧ t = recorded h n ∧ t.extra.length = some n ∧
    h.node h.nodes.length = none ∧ t.node h.nodes.length = some {prototype:=some customProto} := by
  obtain ⟨_,fresh,tail⟩ := unpack ok
  obtain ⟨_,proto,eq⟩ := unpack tail
  obtain ⟨id,empty,small⟩ := of_decide_eq_true (guarded fresh)
  cases eq
  exact ⟨id,empty,small,seen (guarded proto),rfl,rfl,rfl,h.allocate_fresh {prototype:=some customProto},
    h.node_allocate {prototype:=some customProto}⟩

def link (_ : Memory) (i : Nat) : Proxies.Link :=
  if i = proxy then .live src handler
  else if i = resultProxy then .live output resultHandler
  else .ordinary

def isArray (h : Memory) (i : Nat) : Option (Outcome State Bool) :=
  match link h i with
  | .ordinary => some (.normal (branded h i),h)
  | .live target _ => some (.normal (branded h target),h)
  | .revoked => some (.typeError,h)

theorem brands (h : Memory) :
    isArray h proxy = some (.normal true,h) ∧ isArray h resultProxy = some (.normal true,h) :=
  ⟨rfl,rfl⟩

end JsProof.Test262.ArraySparseSplice
