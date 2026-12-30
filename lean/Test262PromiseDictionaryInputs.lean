import Test262PromiseDictionaryNative
import ObjectProxyDispatch

/-!
A fresh projection of ordinary Promise instances. Public object identities and internal promise queue indices are not interchangeable. A selected value must have an actual registered slot, the intrinsic constructor and the intrinsic then method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionary.Inputs
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseDictionaryNative (Item Input Queue Settlement)
open GeneratorMeta (fn functionProto)
abbrev Env := GeneratorMeta.Env

def ctor : ObjectId := 2
def proto : ObjectId := 3
def method : ObjectId := 4
def resolver : ObjectId := 5
def rejector : ObjectId := 6
def error : ObjectId := 7
def trap : ObjectId := 8
def poison : ObjectId := 9

def plain : Object := {prototype:=some 0}
def promise : Object := {prototype:=some proto}
def constructor := fn functionProto "Promise" 1 [
  GeneratorMeta.hidden "resolve" (.object resolver) true,
  GeneratorMeta.hidden "reject" (.object rejector) true]
def holder : Object := {prototype:=some 0,properties:=[
    GeneratorMeta.hidden "constructor" (.object ctor) true,
    GeneratorMeta.hidden "then" (.object method) true]}

def realm : Store :=
  ⟨[{},plain,constructor,holder,fn functionProto "then" 2,fn functionProto "resolve" 1,
     fn functionProto "reject" 1,plain,fn functionProto "getOwnPropertyDescriptor" 0,
     fn functionProto "get" 0],()⟩

structure World where
  heap : Store := realm
  refs : List (ObjectId × Nat) := []
  jobs : Queue := {}
  env : Env := []

def calls : Calls Unit := fun id _ _ h =>
  if id = poison then
    let (e,t) := h.allocate plain
    (.throwValue (.object e),t)
  else (.typeError,h)

def read (h : Store) (id : ObjectId) (k : Key) : Option V := do
  let (.normal v,_) ← Objects.get calls h id k (.object id) h.nodes.length | none
  return v

def allocate (s : World) : ObjectId × World :=
  let (i,t) := s.heap.allocate promise
  (i,{s with heap:=t,refs:=(i,s.jobs.fresh)::s.refs,jobs:=s.jobs.alloc})

def immediate (s : World) (b : Bool) (x : Async.Value) : Option (ObjectId × World) := do
  let field := if b then "reject" else "resolve"
  guard (read s.heap ctor (key field) = some (.object (if b then rejector else resolver)))
  if !b then
    match x with
    | .object i =>
      let .primitive .undef ← read s.heap i (key "then") | none
    | .scalar _ => pure ()
    | _ => none
  let (i,t) := allocate s
  let q ← t.jobs.settle s.jobs.fresh (if b then .rejected x else .fulfilled x)
  return (i,{t with jobs:=q})

def cast (s : World) (id : ObjectId) : Option Nat := do
  let n ← PromiseMethod.lookup id s.refs
  guard (s.jobs.lookup n).isSome
  guard (decide (read s.heap id (key "constructor") = some (.object ctor)))
  guard (decide (read s.heap id (key "then") = some (.object method)))
  return n

def readItem (hooks : Proxies.Hooks Unit) (s : World) (input : ObjectId) (k : Key) :
    Option (Option Item) := do
  let (.normal current,_) ← Proxies.own hooks s.heap input k | none
  if !current.any Descriptor.enumerable then return none
  let (.normal (.object id),_) ← Proxies.get hooks calls s.heap input k (.object input) | none
  return some ⟨k,.native (← cast s id)⟩

def select (hooks : Proxies.Hooks Unit) (s : World) (input : ObjectId) :
    List Key → Option (List Item)
  | [] => some []
  | k::ks => do
    let current ← readItem hooks s input k
    let tail ← select hooks s input ks
    return current.toList ++ tail

/-- Only side-effect-free, ordinary cases and the separate trap which
returns undefined without writing are admitted by the source clients. -/
def collect (hooks : Proxies.Hooks Unit) (s : World) (id : ObjectId)
    (changes : List Settlement := []) : Option Input := do
  guard (read s.heap ctor (key "resolve") = some (.object resolver))
  let (.normal keys,_) ← Proxies.keys hooks s.heap id | none
  let selected ← select hooks s id keys
  return ⟨s.heap,s.jobs,selected,changes⟩

def object (s : World) (o : Object) (changes : List Settlement := []) : Option Input :=
  let (id,t) := s.heap.allocate o
  collect Proxies.inert {s with heap:=t} id changes

theorem fresh (s : World) :
    let p := allocate s
    p.2.heap.node p.1 = some promise ∧ s.heap.node p.1 = none ∧
    p.2.jobs.lookup s.jobs.fresh = some (.pending []) :=
  ⟨s.heap.node_allocate promise,s.heap.allocate_fresh promise,s.jobs.allocated⟩

theorem hidden {hooks : Proxies.Hooks Unit} {s : World} {id k d t}
    (own : Proxies.own hooks s.heap id k = some (.normal d,t))
    (skip : d.any Descriptor.enumerable = false) :
    readItem hooks s id k = some none := by
  unfold readItem
  rw [own]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [skip]; rfl

theorem native {s : World} {id n} (ok : cast s id = some n) :
    PromiseMethod.lookup id s.refs = some n ∧ (s.jobs.lookup n).isSome = true ∧
    read s.heap id (key "constructor") = some (.object ctor) ∧
    read s.heap id (key "then") = some (.object method) := by
  unfold cast at ok
  obtain ⟨j,hit,ok⟩ := Async.bind_some ok
  obtain ⟨_,slot,ok⟩ := Async.bind_some ok
  obtain ⟨_,cls,ok⟩ := Async.bind_some ok
  obtain ⟨_,branch,ok⟩ := Async.bind_some ok
  cases ok
  exact ⟨hit,guarded slot,of_decide_eq_true (guarded cls),of_decide_eq_true (guarded branch)⟩

end JsProof.Test262.PromiseDictionary.Inputs
