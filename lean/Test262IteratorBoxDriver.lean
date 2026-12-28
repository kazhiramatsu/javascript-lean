import Test262IteratorFrom

/-!
A single extension layer adds effectful mapper callbacks, receiver
methods and getters to a flatMap machine. The extra call table
can observe both arguments, allocate a fresh inner iterator or
advance a captured iterator. The suspended cursor is stored in the
shared helper stack. This layer supports one user-facing helper.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorBox
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum number)
open IteratorPlan (Method staticRead hidden iterProto iterCtor)
open IteratorTrace (Memory Response Cell data root setLocal localValue stuck)
open Iteration (Record)
open Iteration.Helper (Request)
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey valueKey doneKey)
open IteratorStream (completed complete_ok Source iteratorKey)
open IteratorFrom (func cfg)

namespace Driver

structure Actions where
  known : Memory → ObjectId → Bool
  run : ObjectId → V → List V → Memory → Option Response

def core (a : Actions) : Hooks Cell :=
  ⟨fun id self args h =>
      if a.known h id then completed h (a.run id self args h)
      else IteratorFrom.call {} id self args h,
    fun h id => a.known h id || IteratorFrom.callable {} h id⟩

theorem entered {a : Actions} {id self args h}
    (known : a.known h id = true)
    (valid : (data ((core a).call id self args h).2).invalid = false) :
    a.run id self args h = some ((core a).call id self args h) := by
  have eq : (core a).call id self args h = completed h (a.run id self args h) :=
    ite_eq_left known
  rw [eq] at valid ⊢
  exact complete_ok valid

def byRequest (q : Request) :=
  if q = .next then IteratorTrace.nextFn else IteratorTrace.returnFn

def property (q : Request) := if q = .next then nextKey else returnKey

def use (a : Actions) (h : Memory) (id : ObjectId) (q : Request) : Response :=
  completed h (IteratorTrace.dispatch (core a) h id q)

def driver (a : Actions) : Hooks Cell :=
  ⟨fun id self args h => match self,args with
    | .object i,[] =>
      if id = IteratorTrace.nextFn then use a h i .next
      else if id = IteratorTrace.returnFn then use a h i .leave
      else (core a).call id self args h
    | _,_ => (core a).call id self args h,
    (core a).callable⟩

theorem request {a h i q}
    (safe : (data ((driver a).call (byRequest q) (.object i) [] h).2).invalid = false) :
    IteratorTrace.Dispatched (core a) h i q ((driver a).call (byRequest q) (.object i) [] h) := by
  have eq : (driver a).call (byRequest q) (.object i) [] h = use a h i q := by cases q <;> rfl
  rw [eq] at safe ⊢
  exact IteratorTrace.dispatch_iff.mp (complete_ok safe)

def ask (a : Actions) (h : Memory) (i : ObjectId) (q : Request) : Option Response := do
  guard (decide (staticRead h i (property q) = some (.object (byRequest q))))
  let out := (driver a).call (byRequest q) (.object i) [] h
  guard (!(data out.2).invalid)
  return out

theorem asked {a h i q out} (ok : ask a h i q = some out) :
    Get (driver a).call h i (property q) (.object i) h.nodes.length
      (.normal (.object (byRequest q)),h) ∧
    IteratorTrace.Dispatched (core a) h i q out ∧ (data out.2).invalid = false := by
  obtain ⟨_,found,rest⟩ := unpack ok
  obtain ⟨_,safe,eq⟩ := unpack rest
  cases eq
  exact ⟨IteratorPlan.static_get (of_decide_eq_true (guarded found)) _,
    request (IteratorTrace.false_of_guard safe),IteratorTrace.false_of_guard safe⟩

def context (a : Actions) : Iteration.Guard.Context Cell :=
  {IteratorStream.context IteratorShape.ordinary with hooks := core a}

def start (a : Actions) (h : Memory) (id f : ObjectId) : Option (ObjectId × Memory) := do
  guard (decide (staticRead h id (key Method.flatMap.label) = some (.object Method.flatMap.id)))
  let (.normal (.none,r),t) ← Iteration.Guard.enter (context a) .fixed .function h (.object f)
    (.object id) | none
  guard (!(data t).invalid)
  let (.normal (.object i),z) := IteratorTrace.createHelper t r (.flatMap f) | none
  return (i,z)

theorem started {a h id f i z} (ok : start a h id f = some (i,z)) :
    Get (core a).call h id (key Method.flatMap.label) (.object id) h.nodes.length
      (.normal (.object Method.flatMap.id),h) ∧
    ∃ r t, Iteration.Guard.Entered (context a) .fixed .function h (.object f) (.object id)
      (.normal (none,r),t) ∧ IteratorTrace.createHelper t r (.flatMap f) = (.normal (.object i),z) := by
  obtain ⟨_,found,rest⟩ := unpack ok
  obtain ⟨⟨exit,t⟩,hit,rest⟩ := unpack rest
  cases exit with
  | normal pair =>
    obtain ⟨limit,r⟩ := pair
    cases limit with
    | none =>
      obtain ⟨_,_,eq⟩ := unpack rest
      cases eq
      exact ⟨IteratorPlan.static_get (of_decide_eq_true (guarded found)) _,r,t,
        Iteration.Guard.enter_iff.mp hit,rfl⟩
    | some => cases rest
  | _ => cases rest

end Driver
end JsProof.Test262.IteratorBox
