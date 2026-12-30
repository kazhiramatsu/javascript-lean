import Test262UsingAccessInput
import ObjectGeneratorResource

/-!
Fresh native promises are heap objects whose job identifiers differ from their heap addresses. Only immediate executors capturing the resolve function are included. The outer caller and the worker are both async even in the using-only variant.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingSuspend
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (Family gate)
open ResourceEffect (Env Frame)
open Resources (Entry Invocation)

open UsingRun (Ticket)
open ResourceStack (load)
open ResourceEffect (assign)
open UsingOrder (hint)

structure Program where
  awaited : Bool
  method : Family
  first : Bool
  second : Bool
  completed : Bool
  deriving Lean.ToExpr, Repr

def Program.kind (p : Program) : Family := hint p.awaited

def Program.subject (p : Program) : UsingAccess.Subject :=
  .single p.method (decide (p.method = .async)) (.write false)

structure Pair where
  release : String
  promise : String
  task : Nat

def first : Pair := ⟨"releaseF1","suspendFPromise1",1⟩
def outer : Pair := ⟨"releaseBody","suspendBodyPromise",2⟩
def second : Pair := ⟨"releaseF2","suspendFPromise2",3⟩
def result := "resultPromise"
def beforeA := "wasDisposedWhileSuspended1"
def beforeB := "wasDisposedWhileSuspended2"
def afterC := "isDisposedAfterCompleted"
def disposed : ResourceEffect.Source := .read "resource" [key "disposed"]
def blank (name : String) : ResourceEffect.Op := .variableDef name (.init (.literal .undef))

def Program.preparation (p : Program) : List ResourceEffect.Op :=
  [.variableDef "resource" (.init (.fresh p.subject.member)),blank UsingSuspend.first.release,
    blank UsingSuspend.first.promise,blank outer.release,blank outer.promise,blank UsingSuspend.second.release,
    blank UsingSuspend.second.promise,blank result,blank beforeA,blank beforeB,blank afterC]

def same (name : String) (b : Bool) : ResourceEffect.Op :=
  .same (.read name []) (.constant (flag b))

def Program.assertions (p : Program) : List ResourceEffect.Op :=
  [same beforeA p.first,same beforeB p.second,same afterC p.completed]

structure Resolver where
  names : Pair
  slot : Nat
  fn : ObjectId

def start (a : Pair) (f : Frame) : Option (Resolver × Frame) := do
  guard (load f.env.family f.heap 2 "Promise" = some (.object 18))
  guard (load f.env.family f.heap 18 "prototype" = some (.object 11))
  let (i,h) := ResourcePromise.fresh 11 f.heap
  let (r,h) := ResourceStack.makeFunction false h
  let t ← assign {f with heap:=h} a.release (.object r)
  let u ← assign t a.promise (.object i)
  return (⟨a,f.heap.extra.store.jobs.fresh,r⟩,u)

def Started (a : Pair) (f : Frame) (r : Resolver) (u : Frame) : Prop :=
  let (i,h) := ResourcePromise.fresh 11 f.heap
  let (fn,v) := ResourceStack.makeFunction false h
  ResourceStack.Reads f.env.family f.heap 2 "Promise" (.object 18) ∧
  ResourceStack.Reads f.env.family f.heap 18 "prototype" (.object 11) ∧
  ResourcePromise.receipt i h = some (.pending []) ∧ ResourceStack.callable v fn = true ∧
  r = ⟨a,f.heap.extra.store.jobs.fresh,fn⟩ ∧
  ∃ t, assign {f with heap:=v} a.release (.object fn) = some t ∧
    assign t a.promise (.object i) = some u

theorem started {a f r u} (ok : start a f = some (r,u)) : Started a f r u := by
  obtain ⟨_,ctor,rest⟩ := unpack ok
  obtain ⟨_,proto,rest⟩ := unpack rest
  obtain ⟨t,one,rest⟩ := unpack rest
  obtain ⟨v,two,last⟩ := unpack rest
  cases last
  exact ⟨ResourceStack.load_iff.mp (gate.mp ctor),ResourceStack.load_iff.mp (gate.mp proto),
    (ResourcePromise.created 11 f.heap).2.2.2.2.1,
    (ResourceStack.marked false (ResourcePromise.fresh 11 f.heap).2).2.1,
    rfl,t,one,two⟩

structure Actors where
  f1 : Resolver
  body : Resolver
  f2 : Resolver
  output : Nat
  handle : ObjectId
  item : Ticket

def acquire (p : Program) (f : Frame) : Option (Actors × Frame) := do
  let (a,t) ← start first f
  let (b,u) ← start outer t
  let (c,v) ← start second u
  let (i,h) := ResourcePromise.fresh 11 v.heap
  let obj ← ResourceEffect.ref v.env h "resource"
  let (ticket,w) ← UsingRun.capture (ResourceEffect.hooks v.env) p.kind obj h
  guard (ticket.wrapped = (p.awaited && decide (p.method = .sync)))
  return (⟨a,b,c,v.heap.extra.store.jobs.fresh,i,ticket⟩,{v with heap:=w})

def Acquired (p : Program) (f : Frame) (r : Actors) (z : Frame) : Prop :=
  ∃ t u v obj w, Started first f r.f1 t ∧ Started outer t r.body u ∧ Started second u r.f2 v ∧
    let (i,h) := ResourcePromise.fresh 11 v.heap
    r.output = v.heap.extra.store.jobs.fresh ∧ ResourceEffect.ref v.env h "resource" = some obj ∧
    UsingRun.Captured (ResourceEffect.hooks v.env) p.kind obj h r.item w ∧
    r.item.wrapped = (p.awaited && decide (p.method = .sync)) ∧
    r.handle = i ∧ z = {v with heap:=w}

theorem acquired {p f r z} (ok : acquire p f = some (r,z)) : Acquired p f r z := by
  obtain ⟨⟨a,t⟩,one,rest⟩ := unpack ok
  obtain ⟨⟨b,u⟩,two,rest⟩ := unpack rest
  obtain ⟨⟨c,v⟩,three,rest⟩ := unpack rest
  obtain ⟨obj,ref,rest⟩ := unpack rest
  obtain ⟨⟨ticket,w⟩,got,rest⟩ := unpack rest
  obtain ⟨_,wrapped,last⟩ := unpack rest
  cases last
  exact ⟨t,u,v,obj,w,started one,started two,started three,rfl,ref,UsingRun.captured got,
    gate.mp wrapped,rfl,rfl⟩

end JsProof.Test262.UsingSuspend
