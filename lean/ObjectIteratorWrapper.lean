import ObjectIteratorFrom
import ObjectIteratorResult
import ObjectIteratorControl

/-!
ECMA-262 (2025) §§27.1.3.2.1.1.1–2. RequireInternalSlot happens
before any access. next uses the captured method. return performs
a fresh GetMethod and creates a new completed result only for a
missing method. Neither method forwards arguments or inspects the
base result, so a primitive return passes through.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration
open Values

namespace From
open Assignment.Closing (Hooks returnKey)
open Helper (Request)
variable {S : Type}

def finish (root : ObjectId) : Outcome S (Option Value) → Outcome S Value
  | (.normal none,h) =>
    let (i,t) := IteratorResult.create h root .undef true
    (.normal (.object i),t)
  | (.normal (some v),h) => (.normal v,h)
  | (.typeError,h) => (.typeError,h)
  | (.throwValue e,h) => (.throwValue e,h)

def afterReturn (ops : Hooks S) (root i : ObjectId) (got : Outcome S Value) :=
  finish root (Assignment.Closing.invoke ops i got)

def apply (ops : Hooks S) (root : ObjectId) (h : Heap S) :
    Option Record → Request → Option (Outcome S Value)
  | none,_ => some (.typeError,h)
  | some r,.next => some (Keyed.Constructor.call ops h r.iterator [] r.method)
  | some r,.leave => do
    let got ← get ops.call h r.iterator returnKey (.object r.iterator) h.nodes.length
    return afterReturn ops root r.iterator got

inductive Applied (ops : Hooks S) (root : ObjectId) (h : Heap S) :
    Option Record → Request → Outcome S Value → Prop where
  | brand : Applied ops root h none q (.typeError,h)
  | next : Applied ops root h (some r) .next (Keyed.Constructor.call ops h r.iterator [] r.method)
  | leave : Get ops.call h r.iterator returnKey (.object r.iterator) h.nodes.length got →
      Applied ops root h (some r) .leave (afterReturn ops root r.iterator got)

variable {ops : Hooks S} {root : ObjectId} {h t : Heap S} {slot : Option Record}
  {req : Request} {out : Outcome S Value}

theorem apply_iff : apply ops root h slot req = some out ↔ Applied ops root h slot req out := by
  constructor
  · intro ok
    cases slot with
    | none => cases ok;exact .brand
    | some r =>
      cases req with
      | next => cases ok;exact .next
      | leave =>
        obtain ⟨got,read,eq⟩ := Assign.bind_some_iff.mp ok
        cases eq
        exact .leave (get_iff.mpr read)
  · intro ok
    cases ok with
    | brand | next => rfl
    | leave read => rw [apply,get_iff.mp read];rfl

theorem unbranded (ops : Hooks S) (root : ObjectId) (h : Heap S) (q : Request) :
    apply ops root h none q = some (.typeError,h) := rfl

theorem direct_next {r : Record} {id} (found : r.method = .object id)
    (callable : ops.callable h id = true) (root : ObjectId) :
    apply ops root h (some r) .next = some (ops.call id (.object r.iterator) [] h) := by
  rw [apply,found,Keyed.Constructor.call,ite_eq_left callable]

theorem direct_return {r : Record} {id} (got : Get ops.call h r.iterator returnKey
    (.object r.iterator) h.nodes.length (.normal (.object id),t))
    (callable : ops.callable t id = true) (root : ObjectId) :
    apply ops root h (some r) .leave = some (ops.call id (.object r.iterator) [] t) := by
  rw [apply,get_iff.mp got]
  change some (afterReturn ops root r.iterator (.normal (.object id),t)) = _
  rw [afterReturn,Assignment.Closing.invoke,ite_eq_left callable]
  cases ops.call id (.object r.iterator) [] t with
  | mk status z => cases status <;> rfl

theorem missing_return {r : Record} {v}
    (got : Get ops.call h r.iterator returnKey (.object r.iterator) h.nodes.length (.normal v,t))
    (missing : v = .undef ∨ v = .primitive .null) (root : ObjectId) :
    ∃ i z, apply ops root h (some r) .leave = some (.normal (.object i),z) ∧
      IteratorResult.Created t root .undef true i z := by
  rw [apply,get_iff.mp got]
  refine ⟨_,_,?_,IteratorResult.created t root .undef true⟩
  cases missing with
  | inl eq | inr eq => cases eq;rfl

theorem next_no_get (ops : Hooks S) (root : ObjectId) (h : Heap S) (i : ObjectId) (fn : Value) :
    apply ops root h (some ⟨i,fn⟩) .next = some (Keyed.Constructor.call ops h i [] fn) := rfl

end From

end JsProof.Objects.Iteration
