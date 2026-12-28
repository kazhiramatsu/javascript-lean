import Test262ArrayIncludesCall

/-!
The first call to Object.defineProperty installs the length getter
on the local object. The getter installs a second, fresh function
during the length read. Its body closes over that same local object.
The two successful assignments use OrdinarySet.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayIncludes
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal)
open IteratorCells.Read (binding value)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool eq3)
open ArrayPrepare.Read (small raises endRaises)
open ArraySearch (Method Request Query Trail Visits Searches)
open Proxies (Link)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)

def attr (id : ObjectId) := plain.put Properties.Field.getter.key (.fresh (.object id))

def hooks (id : ObjectId) : Properties.Hooks State :=
  ⟨IteratorCells.invoke,fun _ j => decide (j = id)⟩

def define (h : Memory) (i : ObjectId) (k : Key) : Option Memory := do
  let (j,t) := h.allocate fn
  let (a,u) := t.allocate (attr j)
  let (.normal (.object r),v) ← Properties.defineProperty .object (hooks j) u u.nodes.length
    (.object i) k (.object a) | none
  guard (decide (r = i))
  return v

def create (h : Memory) : Option (ObjectId × Memory) := do
  let (i,u) := h.allocate plain
  let t ← define u i lengthKey
  return (i,← setValue t global (key "obj") (.object i))

def body (e : Effect) (i : ObjectId) (h : Memory) : Option Memory := do
  let t ← setValue h i (indexKey e.first.1) (.primitive e.first.2)
  setValue t i (indexKey e.second.1) (.primitive e.second.2)

def settle (h : Memory) (v : V) : Option Memory → Outcome State V
  | some t => (.normal v,t)
  | none => (.typeError,h)

def calls (e : Effect) (i : ObjectId) : Calls State := fun f self args h =>
  if self = .object i ∧ args = [] then
    if f = i+1 then settle h (.primitive (.number e.length)) (define h i (indexKey 0))
    else if f = i+4 then settle h (.primitive e.returned) (body e i h)
    else (.typeError,h)
  else (.typeError,h)

def access (e : Effect) (i : ObjectId) : Lookup :=
  fun h r k => Objects.get (calls e i) h r k (.object r) h.nodes.length

variable {h t : Memory} {i : ObjectId} {e : Effect} {k : Key} {v : V}

theorem defined (ok : define h i k = some t) :
    ∃ j u a v d next before after,
      h.node j = none ∧ h.allocate fn = (j,u) ∧ u.node a = none ∧ u.allocate (attr j) = (a,v) ∧
      Properties.toDescriptor (hooks j) v v.nodes.length (.object a) = some (.normal d,next) ∧
      d.valid = true ∧ next.node i = some before ∧ Properties.Applied before k d after ∧
      t.node i = some after ∧ t = next.setNode i after := by
  obtain ⟨⟨status,_⟩,made,rest⟩ := unpack ok
  cases status with
  | normal x =>
    cases x with
    | object =>
      obtain ⟨_,same,last⟩ := unpack rest
      cases last
      cases of_decide_eq_true (guarded same)
      obtain ⟨_,_,_,_,effects⟩ := Properties.successful_definition made
      exact ⟨_,_,_,_,_,_,_,_,h.allocate_fresh fn,rfl,(h.allocate fn).2.allocate_fresh (attr (h.allocate fn).1),rfl,effects⟩
    | _ => cases rest
  | _ => cases rest

theorem initialized (ok : create h = some (i,t)) :
    ∃ u v, h.node i = none ∧ h.allocate plain = (i,u) ∧ define u i lengthKey = some v ∧
      Set IteratorCells.invoke v global (key "obj") (.object i) (.object global)
        v.nodes.length (.normal true,t) := by
  obtain ⟨_,made,rest⟩ := unpack ok
  obtain ⟨_,assign,last⟩ := unpack rest
  cases last
  exact ⟨_,_,h.allocate_fresh plain,rfl,made,assigned assign⟩

theorem ordinary (ok : access e i h i k = some (.normal v,t)) :
    Get (calls e i) h i k (.object i) h.nodes.length (.normal v,t) := get_iff.mpr ok

theorem installs_zero
    (ok : calls e i (i+1) (.object i) [] h = (.normal v,t)) :
    v = .primitive (.number e.length) ∧ define h i (indexKey 0) = some t := by
  rw [calls,ite_eq_left ⟨rfl,rfl⟩,ite_eq_left rfl] at ok
  cases made : define h i (indexKey 0) with
  | none => rw [made] at ok;cases ok
  | some => rw [made] at ok;cases ok;exact ⟨rfl,rfl⟩

theorem stores
    (ok : calls e i (i+4) (.object i) [] h = (.normal v,t)) :
    v = .primitive e.returned ∧
    ∃ s, Set IteratorCells.invoke h i (indexKey e.first.1) (.primitive e.first.2)
      (.object i) h.nodes.length (.normal true,s) ∧
      Set IteratorCells.invoke s i (indexKey e.second.1) (.primitive e.second.2)
      (.object i) s.nodes.length (.normal true,t) := by
  have diff : i+4 ≠ i+1 := fun eq => (by decide : 4 ≠ 1) (Nat.add_left_cancel eq)
  rw [calls,ite_eq_left ⟨rfl,rfl⟩,ite_eq_right diff,ite_eq_left rfl] at ok
  cases ran : body e i h with
  | none => rw [ran] at ok;cases ok
  | some =>
    rw [ran] at ok;cases ok
    obtain ⟨_,first,second⟩ := unpack ran
    exact ⟨rfl,_,assigned first,assigned second⟩
end JsProof.Test262.ArrayIncludes
