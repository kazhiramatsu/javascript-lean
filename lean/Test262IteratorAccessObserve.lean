import Test262IteratorAccessInvoke

/-!
The empty for-of body still requests values until exhausted.
Destructuring reads done before value in the specified lexical
environment. Assignment to iter changes only the source binding,
not the receiver already stored by the active helper.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorAccess
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method Binding staticRead hidden iterProto)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration.Helper (Request)
open IteratorTrace (Cell Memory Response data save stuck root arrayProto helperProto)
open Iteration (Record)
open IteratorTrace (bump localValue setLocal dispatch createHelper)
open IteratorStream (completed complete_ok)
def drained (ctx : Context) (h : Memory) (i : ObjectId) : Option Memory := do
  let fn ← IteratorStream.methodId ordinary h i
  let (r,t) ← IteratorStream.iterated ordinary h i fn
  let (.normal (.items _),z) ← Iteration.Eager.drive (consume ctx) r t ⟨.collect [],0⟩ 24 | none
  guard (!(data z).invalid)
  return z

theorem drained_sound {ctx h i z} (ok : drained ctx h i = some z) :
    ∃ fn r t n xs, IteratorStream.methodId ordinary h i = some fn ∧ IteratorStream.iterated ordinary h i fn = some (r,t) ∧
      n ≤ 24 ∧ Iteration.Eager.Reaches (consume ctx) r t ⟨.collect [],0⟩ n (.normal (.items xs),z) ∧
      (data z).invalid = false := by
  obtain ⟨fn,hit,rest⟩ := unpack ok
  obtain ⟨⟨r,t⟩,opened,rest⟩ := unpack rest
  obtain ⟨⟨exit,u⟩,ran,rest⟩ := unpack rest
  cases exit with
  | normal result =>
    cases result with
    | items xs =>
      obtain ⟨_,valid,eq⟩ := unpack rest
      cases eq
      obtain ⟨n,le,reached⟩ := Iteration.Eager.drive_iff.mp ran
      exact ⟨fn,r,t,n,xs,hit,opened,le,reached,IteratorTrace.false_of_guard valid⟩
    | _ => cases rest
  | _ => cases rest

def destructure (ctx : Context) (h : Memory) (i : ObjectId) : Option Memory := do
  guard (decide (staticRead h i nextKey = some (.object IteratorTrace.nextFn)))
  let (.normal (.object id),t) ← dispatch (hooks ctx) h i .next | none
  guard (!(data t).invalid)
  let d ← staticRead t id doneKey
  let u := setLocal t "done" true d
  let v ← staticRead u id valueKey
  return setLocal u "value" true v

theorem destructured {ctx h i z} (ok : destructure ctx h i = some z) :
    Get (call ctx) h i nextKey (.object i) h.nodes.length
      (.normal (.object IteratorTrace.nextFn),h) ∧
    ∃ id t d v, IteratorTrace.Dispatched (hooks ctx) h i .next (.normal (.object id),t) ∧
      Get (call ctx) t id doneKey (.object id) t.nodes.length (.normal d,t) ∧
      (let u := setLocal t "done" true d
       Get (call ctx) u id valueKey (.object id) u.nodes.length (.normal v,u) ∧
       z = setLocal u "value" true v) := by
  obtain ⟨_,got,rest⟩ := unpack ok
  obtain ⟨⟨out,t⟩,ran,rest⟩ := unpack rest
  cases out with
  | normal val =>
    cases val with
    | object id =>
      obtain ⟨_,_,rest⟩ := unpack rest
      obtain ⟨d,one,rest⟩ := unpack rest
      obtain ⟨v,two,eq⟩ := unpack rest
      cases eq
      exact ⟨IteratorPlan.static_get (of_decide_eq_true (guarded got)) _,
        id,t,d,v,IteratorTrace.dispatch_iff.mp ran,IteratorPlan.static_get one _,
        IteratorPlan.static_get two _,rfl⟩
    | _ => cases rest
  | _ => cases rest

def bindResult (h : Memory) (v : V) : Option (Binding × String) → Option Memory
  | none => some h
  | some (b,x) => do
    let writable ← IteratorTrace.reserve h b x
    return setLocal h x writable v

def observe (ctx : Context) (h : Memory) (v : V) : Receipt → Option Memory
  | .discard => some h
  | .same d => do
    guard (decide (v = .primitive d))
    return h
  | .compare xs => do
    let .object id := v | none
    guard (decide (IteratorStream.readArray h id = some (xs.map Value.primitive)))
    return h
  | .next => do
    let .object i := v | none
    destructure ctx h i
  | .consume => do
    let .object i := v | none
    drained ctx h i

theorem compared {ctx h v xs z} (ok : observe ctx h v (.compare xs) = some z) :
    h = z ∧ ∃ i, v = .object i ∧ IteratorStream.readArray z i = some (xs.map Value.primitive) := by
  cases v with
  | object i =>
    obtain ⟨_,got,eq⟩ := unpack ok
    cases eq
    exact ⟨rfl,i,rfl,of_decide_eq_true (guarded got)⟩
  | _ => cases ok

def checks (h : Memory) : List Check → Bool
  | [] => true
  | a::more => decide (localValue h a.name = some (.primitive a.value)) && checks h more

theorem observed {h tests} (ok : checks h tests = true) {a} (member : a ∈ tests) :
    localValue h a.name = some (.primitive a.value) := by
  induction tests with
  | nil => cases member
  | cons x xs ih =>
    obtain ⟨hit,rest⟩ := Bool.and_eq_true_iff.mp ok
    cases member with
    | head => exact of_decide_eq_true hit
    | tail _ later => exact ih rest later
end JsProof.Test262.IteratorAccess
