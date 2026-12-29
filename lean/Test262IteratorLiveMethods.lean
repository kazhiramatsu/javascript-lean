import Test262IteratorLiveStart

/-! Wrapper requests consult the wrapper's actual method property.
Only next reads the captured method. A return lookup sees the
current iterator, including writes after conversion. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorLive
open Objects Values
open IteratorTrace (Memory Response data root)
open IteratorPlan (staticRead static_get)
open IteratorFrom (ObjectResult result property)
open GeneratorMeta (V key guarded)
open Iteration.Helper (Request)
open Keyed.Constructor (doneKey valueKey)

def perform (s : State) (q : Request) (_args : List V) : Option Response := do
  guard (decide (staticRead s.heap s.handle.id (property q) = some (.object (IteratorFrom.fn q))))
  let out ← Iteration.From.apply (hooks s.receiver s.table) root s.heap s.handle.slot q
  guard (!(data out.2).invalid)
  return out

def Performed (s : State) (q : Request) (out : Response) :=
  Get (call s.receiver s.table) s.heap s.handle.id (property q) (.object s.handle.id)
    s.heap.nodes.length (.normal (.object (IteratorFrom.fn q)),s.heap) ∧
  Iteration.From.Applied (hooks s.receiver s.table) root s.heap s.handle.slot q out ∧
  (data out.2).invalid = false

theorem performed {s q args out} (ok : perform s q args = some out) : Performed s q out := by
  obtain ⟨_,method,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨a,ran,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,valid,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  exact ⟨static_get (of_decide_eq_true (guarded method)) _,Iteration.From.apply_iff.mp ran,
    IteratorTrace.false_of_guard valid⟩

theorem ignores (s : State) (q : Request) (args : List V) :
    perform s q args = perform s q [] := rfl

theorem captured_next {s args out r}
    (ok : perform s .next args = some out) (slot : s.handle.slot = some r) :
    out = Keyed.Constructor.call (hooks s.receiver s.table) s.heap r.iterator [] r.method := by
  have called := (performed ok).2.1
  rw [slot] at called
  cases called
  rfl

theorem live_return {s args out r}
    (ok : perform s .leave args = some out) (slot : s.handle.slot = some r) :
    ∃ got, Get (call s.receiver s.table) s.heap r.iterator Assignment.Closing.returnKey
        (.object r.iterator) s.heap.nodes.length got ∧
      out = Iteration.From.afterReturn (hooks s.receiver s.table) root r.iterator got := by
  have called := (performed ok).2.1
  rw [slot] at called
  cases called with
  | leave got => exact ⟨_,got,rfl⟩

inductive Wanted where
  | ignored
  | error (name : String)
  | fields (expected : ObjectResult)
  deriving Repr, Lean.ToExpr

def expect : Wanted → Response → Bool
  | .ignored,(.normal _,_) => true
  | .error name,(.throwValue (.object err),h) =>
    IteratorTrace.found h (some name) (.throwValue (.object err))
  | .fields x,(.normal (.object i),h) =>
    decide (staticRead h i doneKey = some (IteratorClosure.on x.done)) &&
    decide (staticRead h i valueKey = some (.primitive x.value))
  | _,_ => false

inductive Expected : Wanted → Response → Prop where
  | ignored : Expected .ignored (.normal v,h)
  | error : IteratorPlan.initial.extra.errors.lookup name = some ctor →
      Get IteratorTrace.call h err (key "constructor") (.object err) h.nodes.length
        (.normal (.object ctor),h) →
      Expected (.error name) (.throwValue (.object err),h)
  | fields : Get IteratorTrace.call h i doneKey (.object i) h.nodes.length
        (.normal (IteratorClosure.on x.done),h) →
      Get IteratorTrace.call h i valueKey (.object i) h.nodes.length
        (.normal (.primitive x.value),h) →
      Expected (.fields x) (.normal (.object i),h)

theorem expected {goal out} (ok : expect goal out = true) : Expected goal out := by
  unfold expect at ok
  split at ok
  · exact .ignored
  · obtain ⟨_,ctor,hit⟩ := IteratorTrace.constructor_observed ok
    exact .error ctor hit
  · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact .fields (static_get (of_decide_eq_true a) _) (static_get (of_decide_eq_true b) _)
  · cases ok

end JsProof.Test262.IteratorLive
