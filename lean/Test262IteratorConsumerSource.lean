import Test262IteratorConsumerHelper

/-! One derived class with an inherited next method, or a factory
creating a new arrow and a new ordinary object each time. In the
former case the constructor uses ordinary Set after super(). In the
latter case Object.setPrototypeOf must actually succeed. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorConsumer
open Objects
open GeneratorMeta (V key)
open IteratorTrace (Memory Cell stuck root)
open IteratorPlan (iterProto hidden)
open IteratorInputs (userNext)
open Keyed.Constructor (nextKey valueKey)
open Iteration.Guard (Context)

inductive Mode where
  | mapped | reduced
  deriving Repr, Lean.ToExpr

def start : Mode → Option (Option ObjectId × Memory)
  | .mapped => some (none,IteratorInputs.start)
  | .reduced => do
    let (cls,h) ← IteratorShape.derive IteratorInputs.start
    let p ← IteratorShape.readPrototype h cls
    let obj ← h.node p
    return (some cls,h.setNode p (obj.put nextKey (hidden userNext)))

def Started (m : Mode) (cls : Option ObjectId) (h : Memory) :=
  match m with
  | .mapped => cls = none ∧ h = IteratorInputs.start
  | .reduced => ∃ c t p obj, cls = some c ∧ IteratorShape.Derived IteratorInputs.start c t ∧
      (∀ op : Calls Cell, Get op t c (key "prototype") (.object c) t.nodes.length
        (.normal (.object p),t)) ∧ t.node p = some obj ∧
      h = t.setNode p (obj.put nextKey (hidden userNext))

theorem started {m cls h} (ok : start m = some (cls,h)) : Started m cls h := by
  cases m with
  | mapped => cases ok; exact ⟨rfl,rfl⟩
  | reduced =>
    rw [start] at ok
    obtain ⟨⟨c,t⟩,defined,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨p,pro,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨obj,node,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    exact ⟨c,t,p,obj,rfl,IteratorShape.derived_iff.mp defined,
      IteratorShape.readPrototype_ok pro,node,rfl⟩

structure Receiver where
  id : ObjectId
  fn : ObjectId
  heap : Memory

def plain (fn : ObjectId) : Objects.Object :=
  {prototype := some root, properties := [(nextKey,.fresh (.object fn))]}

def build (h : Memory) (v : V) : Option ObjectId → Option Receiver
  | some cls => do
    let (i,t) ← IteratorAdapt.instantiate h cls true
    let u ← IteratorLive.write t i valueKey v
    return ⟨i,userNext,u⟩
  | none => do
    let (fn,t) := h.allocate IteratorShape.ordinaryFunction
    let (i,u) := t.allocate (plain fn)
    let (.normal true,z) ← Prototypes.set u i (some iterProto) | none
    return ⟨i,fn,z⟩

def Built (h : Memory) (v : V) (cls : Option ObjectId) (r : Receiver) :=
  match cls with
  | some c => ∃ t : Memory, ∃ p,
    (∀ op : Calls Cell, Get op h c (key "prototype") (.object c) h.nodes.length
      (.normal (.object p),h)) ∧ h.node r.id = none ∧
    t.node r.id = some ({prototype := some p} : Objects.Object) ∧ r.fn = userNext ∧
    Objects.Set IteratorTrace.call t r.id valueKey v (.object r.id) t.nodes.length
      (.normal true,r.heap)
  | none => ∃ t u, h.allocate IteratorShape.ordinaryFunction = (r.fn,t) ∧
    t.allocate (plain r.fn) = (r.id,u) ∧ Prototypes.Modified u r.id (some iterProto)
      (.normal true,r.heap)

theorem built {h v cls r} (ok : build h v cls = some r) : Built h v cls r := by
  cases cls <;> rw [build] at ok
  case some c =>
    obtain ⟨⟨i,t⟩,newInstance,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨u,written,eq⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨p,read,unused,node⟩ := IteratorAdapt.instantiated newInstance
    cases eq
    exact ⟨t,p,read,unused,node,rfl,IteratorLive.written written⟩
  case none =>
    let f := h.allocate IteratorShape.ordinaryFunction
    let x := f.2.allocate (plain f.1)
    obtain ⟨⟨exit,z⟩,setProto,eq⟩ := Assign.bind_some_iff.mp ok
    cases exit with
    | normal answer =>
      cases answer with
      | false => cases eq
      | true => cases eq; exact ⟨f.2,x.2,rfl,rfl,Prototypes.set_sound setProto⟩
    | _ => cases eq

def context (v : V) (r : Receiver) (cls : Option ObjectId) : Context Cell :=
  {IteratorInputs.context with hooks := {
    callable := fun h i => i == r.fn || IteratorInputs.hooks.callable h i
    call := fun fn self args h =>
      if fn == r.fn && decide (self = .object r.id) && args.isEmpty then
        match cls with
        | none => (.normal v,h)
        | some _ => (get IteratorTrace.call h r.id valueKey self h.nodes.length).getD (stuck h)
      else stuck h}}

end JsProof.Test262.IteratorConsumer
