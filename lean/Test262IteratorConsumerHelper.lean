import Test262IteratorPass
import ObjectPrototype

/-! Unlike the direct wrapper, iteration through an eager or lazy
consumer checks that each next result is an object. A lazy method
first allocates a suspended helper. The TypeError must come from the
later request and not from an earlier method lookup. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorConsumer
open Objects
open GeneratorMeta (V guarded)
open IteratorTrace (Memory Cell Response data)
open IteratorPlan (Method staticRead static_get)
open IteratorInputs (intrinsicAt)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey)
open Iteration.Helper (Request)
open Iteration.Guard (Context)
open Iteration (Record Moved)

theorem nonobject {S : Type} {ops : Hooks S} {h t : Heap S} {r : Record} {x : V}
    (returned : Keyed.Constructor.call ops h r.iterator [] r.method = (.normal x,t))
    (primitive : ∀ i, x ≠ .object i) :
    Moved ops true r h (.failed .advance .typeError,t) := by
  apply Iteration.Moved.callError
  rw [Iteration.advance,returned]
  cases x with
  | object i => exact False.elim (primitive i rfl)
  | _ => rfl

def beginHelper (c : Context Cell) (m : Method) (h : Memory) (i : ObjectId) (arg : V) :
    Option (ObjectId × Memory) := do
  guard m.suspends
  guard (intrinsicAt h i m)
  let (.normal (.object j),t) ← IteratorInputs.dispatch c 4 m h (.object i) arg none | none
  guard (!(data t).invalid)
  return (j,t)

def Began (c : Context Cell) (m : Method) (h : Memory) (i : ObjectId) (arg : V)
    (j : ObjectId) (t : Memory) :=
  m.suspends = true ∧
  Get c.hooks.call h i (GeneratorMeta.key m.label) (.object i) h.nodes.length
    (.normal (.object m.id),h) ∧
  IteratorInputs.Dispatched c 4 m h (.object i) arg none (.normal (.object j),t) ∧
  (data t).invalid = false

theorem began {c m h i arg j t} (ok : beginHelper c m h i arg = some (j,t)) :
    Began c m h i arg j t := by
  obtain ⟨_,lazy,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,hit,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨tag,s⟩,called,rest⟩ := Assign.bind_some_iff.mp rest
  cases tag with
  | normal v =>
    cases v with
    | object k =>
      obtain ⟨_,clean,eq⟩ := Assign.bind_some_iff.mp rest
      cases eq
      exact ⟨guarded lazy,static_get (of_decide_eq_true (guarded hit)) _,
        IteratorInputs.dispatched called,IteratorTrace.false_of_guard clean⟩
    | _ => cases rest
  | _ => cases rest

def function : Request → ObjectId
  | .next => IteratorTrace.nextFn
  | .leave => IteratorTrace.returnFn

def resume (ops : Hooks Cell) (h : Memory) (id : ObjectId) (q : Request) (_args : List V) :
    Option Response := do
  guard (decide (staticRead h id (IteratorFrom.property q) = some (.object (function q))))
  let r ← IteratorTrace.dispatch ops h id q
  guard (!(data r.2).invalid)
  return r

def Resumed (ops : Hooks Cell) (h : Memory) (id : ObjectId) (q : Request) (out : Response) :=
  Get ops.call h id (IteratorFrom.property q) (.object id) h.nodes.length
    (.normal (.object (function q)),h) ∧
  IteratorTrace.Dispatched ops h id q out ∧ (data out.2).invalid = false

theorem resumed {ops h id q args out} (ok : resume ops h id q args = some out) :
    Resumed ops h id q out := by
  obtain ⟨_,got,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,called,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,valid,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  exact ⟨static_get (of_decide_eq_true (guarded got)) _,IteratorTrace.dispatch_iff.mp called,
    IteratorTrace.false_of_guard valid⟩

theorem ignores (ops : Hooks Cell) (h : Memory) (id : ObjectId) (q : Request) (args : List V) :
    resume ops h id q args = resume ops h id q [] := rfl

end JsProof.Test262.IteratorConsumer
