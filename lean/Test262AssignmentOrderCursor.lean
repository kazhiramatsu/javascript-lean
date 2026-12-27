import Test262AssignmentOrderRealm

/-!
Keep the iterator method and cached next method separate. A successful
done getter returning true suppresses both Get(value) and IteratorClose.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put lookup)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Compound.Property (Expression Hooks)
open CompoundAccess (require_eq)

def cursorSource (h : World) : Option (V × World) := do
  let (next,h) := function h "iterator.next" .undef
  let (iterator,h) := ObjectBox.literalObject h [(key "next",next)]
  let (src,h) := ObjectBox.literalObject (put h "iterator" iterator) []
  let .object id := src | none
  let (fn,t) := function (put h "source" src) "source.iterator" iterator
  let (.normal true,z) ← Objects.set CompoundAccess.plain.calls t id (.symbol 0) fn src
    t.nodes.length | none
  return (src,z)

structure Record where
  iterator : V
  next : V

def acquire (code : Iterator) (h : World) (src : V) : Option (Record × World) := do
  let .object id := src | none
  let method ← ObjectBox.read h id (.symbol 0)
  let (.normal (.object iterator),t) ← dispatch "source" ".iterator" code.start 0 h method src [] | none
  let next ← ObjectBox.read t iterator (key "next")
  return (⟨.object iterator,next⟩,t)

def result (h : World) : Option (V × World) := do
  let (.object done,h) := function h "result.done" (flag true) | none
  let (.object value,h) := function h "result.value" .undef | none
  return allocate h "result" {
    prototype := some ObjectBox.Brand.ordinary.prototype
    properties := [(key "done",.accessor (some done) none true true),
      (key "value",.accessor (some value) none true true)]}

def resultCalls (code : Iterator) : Objects.Calls State := fun fn self args h =>
  if decide (ObjectBox.lookup h "result.done" = some (.object fn)) then
    calls "result" ".done" code.done 0 fn self args h
  else calls "result" ".value" code.value 0 fn self args h

def next (code : Iterator) (record : Record) (h : World) : Option (ObjectId × World) := do
  let (.normal _,t) ← dispatch "iterator" ".next" code.next 0 h record.next record.iterator [] | none
  let (.object id,u) ← result t | none
  return (id,u)

def step (code : Iterator) (record : Record) : Expression State := fun h => do
  let (id,t) ← next code record h
  let (.normal done,u) ← Objects.get (resultCalls code) t id (key "done") (.object id)
    t.nodes.length | none
  guard (decide (done = flag true))
  return (.normal .undef,u)

def Exhausted (code : Iterator) (record : Record) (h u : World) : Prop :=
  ∃ id t, next code record h = some (id,t) ∧
    Get (resultCalls code) t id (key "done") (.object id) t.nodes.length (.normal (flag true),u)

variable {code : Iterator} {record : Record} {h u : World} {v : V}

theorem step_iff : step code record h = some (.normal v,u) ↔
    v = .undef ∧ Exhausted code record h u := by
  unfold step
  constructor
  · intro ok
    obtain ⟨⟨id,t⟩,ran,ok⟩ := unpack ok
    obtain ⟨⟨status,_⟩,read,ok⟩ := unpack ok
    cases status <;> try cases ok
    obtain ⟨_,eq,done⟩ := unpack ok
    cases done
    rw [of_decide_eq_true (guarded eq)] at read
    exact ⟨rfl,id,t,ran,get_iff.mpr read⟩
  · rintro ⟨rfl,id,t,ran,read⟩
    exact repack ran (repack (get_iff.mp read) (repack (require_eq rfl) rfl))

theorem get_done_only {id fn : ObjectId}
    (slot : ObjectBox.lookup h "result.done" = some (.object fn))
    (called : resultCalls code fn (.object id) [] h = (.normal v,u)) :
    Pushed h code.done u := by
  rw [resultCalls,decide_eq_true slot] at called
  exact (call_logged called).2.2.2.2
end JsProof.Test262.AssignmentOrder
