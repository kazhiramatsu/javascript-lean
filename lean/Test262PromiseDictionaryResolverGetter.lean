import Test262PromiseDictionaryResolverRead
import Test262PromiseDictionaryNative
import ObjectDefineOwn
import ObjectAccess
import ObjectKeys

/-!
Save the intrinsic before replacement. Every access of the installed getter allocates a fresh callable. The getter has its own counter; calls of the cached result increment a distinct counter and forward the unmodified arguments object to the intrinsic.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryResolver
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (fn functionProto)
open PromiseDictionaryNative (Input Item)
abbrev StaticTrace := List (ObjectId × V × List V)
abbrev Memory := Heap StaticTrace
def ctor : ObjectId := 2
def original : ObjectId := 3
def accessor : ObjectId := 4
def input : ObjectId := 5
def cached : ObjectId := 6
def r := key "resolve"
def plain : Object := {prototype:=some 0}
def intrinsic := (fn functionProto "Promise" 1).put r (.data (.object original) true false true)

def data (x : Trial) := (plain.put (key "first") (.fresh (num x.left))).put
  (key "second") (.fresh (num x.right))

def source (x : Trial) : Memory :=
  ⟨[{},plain,intrinsic,fn functionProto "resolve" 1,fn functionProto "get" 0,data x],[]⟩

def logCall (h : Memory) (f : ObjectId) (this : V) (args : List V) :=
  {h with extra:=h.extra ++ [(f,this,args)]}

def readGetter : Calls StaticTrace := fun f this args h =>
  if f = accessor then
    let (id,t) := (logCall h f this args).allocate (fn functionProto "" 0)
    (.normal (.object id),t)
  else (.typeError,h)

def get (h : Memory) (id : ObjectId) (k : Key) :=
  Objects.get readGetter h id k (.object id) h.nodes.length

def replace (x : Trial) : Option (ObjectId × ObjectId × Memory) := do
  let (.normal (.object saved),h) ← get (source x) ctor r | none
  let c ← Properties.define (← h.node ctor) r {configurable:=some true,getter:=some (some accessor)}
  let o ← Properties.define (← h.node input) (key "hidden")
    {value:=some (num x.hidden),enumerable:=some false}
  let t := (h.setNode ctor c).setNode input o
  let (.normal (.object method),u) ← get t ctor r | none
  return (saved,method,u)

def walk (saved method : ObjectId) (h : Memory) : List Key → Option (List Item × Memory)
  | [] => some ([],h)
  | k::ks => do
    let o ← h.node input
    let some current := o.own k | none
    if !current.enumerable then return ← walk saved method h ks
    let (.normal (.primitive d),h) ← get h input k | none
    guard (method = cached ∧ saved = original)
    let h := logCall h method (.object ctor) [.primitive d]
    let h := logCall h saved (.object ctor) [.primitive d]
    let (tail,t) ← walk saved method h ks
    return (⟨k,.primitive d⟩::tail,t)

def assemble (x : Trial) : Option (Input × StaticTrace) := do
  let (saved,method,h) ← replace x
  let (items,t) ← walk saved method h (← h.node input).ownKeys
  return (⟨⟨t.nodes,()⟩,{},items,[]⟩,t.extra)

def readings (x : Trial) : StaticTrace :=
  [(accessor,.object ctor,[]),(cached,.object ctor,[num x.left]),(original,.object ctor,[num x.left]),
   (cached,.object ctor,[num x.right]),(original,.object ctor,[num x.right])]

def count (events : StaticTrace) (f : ObjectId) :=
  (events.filter (fun e => e.1 == f)).length

theorem timing (x : Trial) :
    count (readings x) accessor = 1 ∧ count (readings x) cached = 2 ∧
    count (readings x) original = 2 := ⟨rfl,rfl,rfl⟩

theorem acquired_once (x : Trial) :
    ∃ h, replace x = some (original,cached,h) ∧ h.extra = [(accessor,.object ctor,[])] ∧
      (h.node ctor).bind (fun c => c.own r) = some (.accessor (some accessor) none false true) ∧
      (h.node input).bind (fun o => o.own (key "hidden")) =
        some (.data (num x.hidden) false false false) := ⟨_,rfl,rfl,rfl,rfl⟩

theorem getter_order (x : Trial) :
    ∃ state, assemble x = some (state,readings x) ∧
      state.items = [⟨key "first",.primitive (.number (Number.ofNat x.left))⟩,
        ⟨key "second",.primitive (.number (Number.ofNat x.right))⟩] := ⟨_,rfl,rfl⟩
end JsProof.Test262.PromiseDictionaryResolver
