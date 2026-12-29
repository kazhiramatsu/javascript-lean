import Test262IteratorLazy
import ObjectBoundMetadataRules

/-! An iterator method is already callable. Binding it allocates a
new function and reads the target's length and name. Calling that
new function later is a separate action. No next method is read by
binding itself. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorBinding
open Objects
open GeneratorMeta (V key guarded)
open IteratorTrace (Memory root)
open IteratorPlan (Method staticRead static_get iterProto)
open IteratorInputs (intrinsicAt hooks Lookup)
open IteratorShape (functionProto)

def bindId := IteratorInputs.start.nodes.length
def bindKey := key "bind"
def home : Memory :=
  let h := (IteratorInputs.start.allocate IteratorShape.ordinaryFunction).2
  h.setNode functionProto ({prototype := some root, properties := [(bindKey,IteratorPlan.hidden bindId)]})

theorem intrinsic (m : Method) :
    intrinsicAt home iterProto m = true ∧ staticRead home m.id bindKey = some (.object bindId) := by
  cases m <;> exact ⟨rfl,rfl⟩

structure Bound where
  id : ObjectId
  binding : BoundForward.Binding
  heap : Memory

def bind (h : Memory) (m : Method) (self arg : V) : Option Bound := do
  guard (intrinsicAt h iterProto m)
  guard (decide (staticRead h m.id bindKey = some (.object bindId)))
  let (.normal id,t) ← BoundMetadata.bind hooks.call m.id 1 h | none
  return ⟨id,⟨m.id,self,[arg]⟩,t⟩

def Captured (h : Memory) (m : Method) (self arg : V) (b : Bound) :=
  Lookup h iterProto m ∧
  Get hooks.call h m.id bindKey (.object m.id) h.nodes.length (.normal (.object bindId),h) ∧
  BoundMetadata.Bound hooks.call m.id 1 h (.normal b.id,b.heap) ∧
  b.id = h.nodes.length ∧ b.binding = ⟨m.id,self,[arg]⟩

theorem captured {h m self arg b} (ok : bind h m self arg = some b) :
    Captured h m self arg b := by
  obtain ⟨_,read,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,hit,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨tag,t⟩,ran,eq⟩ := Assign.bind_some_iff.mp rest
  cases tag with
  | normal i =>
    cases eq
    have done := BoundMetadata.bind_iff.mp ran
    exact ⟨IteratorInputs.lookup_ok (guarded read),
      static_get (of_decide_eq_true (guarded hit)) _,done,(BoundMetadata.normal done).1,rfl⟩
  | _ => cases eq

theorem forwarded {h m self arg b out}
    (made : Captured h m self arg b)
    (called : b.binding.invoke (IteratorInputs.call m) b.heap .undef [] = some out) :
    IteratorInputs.Dispatched IteratorInputs.context 4 m b.heap self arg none out := by
  rw [made.2.2.2.2] at called
  exact IteratorInputs.dispatched called

end JsProof.Test262.IteratorBinding
