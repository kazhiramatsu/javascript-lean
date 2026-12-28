import Test262IteratorFromInputs

/-!
A getter defined on a class that does not inherit from Iterator
returns a fresh counting closure or throws the harness error. The
prototype test exercises inherited Iterator.from and compares the
ordinary prototypes reached by each result.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorFrom
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method staticRead hidden iterProto iterCtor)
open IteratorTrace (Memory Response Cell data root setLocal localValue stuck)
open IteratorShape (ordinary fromId functionProto)
open Iteration (Record)
open Iteration.Helper (Request)
open Iteration.From (Handle)
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey valueKey doneKey)
open IteratorStream (completed complete_ok Source)

def getter (h : Memory) (source : Option Source) : Option (Env × V × Memory) := do
  let code := match source with
    | some g => User.generate g
    | none => .failed
  let (id,t) := h.allocate func
  let (ctor,u) := t.allocate (IteratorPlan.ctorObject (t.nodes.length+1) (some functionProto))
  let (_,z) := u.allocate {prototype := some root,properties :=
    [(key "constructor",hidden ctor),(nextKey,.accessor (some id) none false true)]}
  let (obj,z) ← IteratorTrace.instanceOf z ctor
  return (⟨[(id,code)],source⟩,.object obj,z)

def throwing : Option Memory := do
  let (env,v,t) ← getter initial none
  let (.throwValue (.object i),z) ← convert env iterCtor t v | none
  let ctor ← IteratorPlan.initial.extra.errors.lookup "Test262Error"
  guard (decide (staticRead z i (key "constructor") = some (.object ctor)))
  return z

theorem threw {z} (ok : throwing = some z) :
    ∃ env v t i ctor, getter initial none = some (env,v,t) ∧
      Iteration.From.Returned (hooks env) cfg t v (.throwValue (.object i),z) ∧
      IteratorPlan.initial.extra.errors.lookup "Test262Error" = some ctor ∧
      Get (call env) z i (key "constructor") (.object i) z.nodes.length (.normal (.object ctor),z) := by
  obtain ⟨⟨env,v,t⟩,ready,rest⟩ := unpack ok
  obtain ⟨⟨status,u⟩,ran,rest⟩ := unpack rest
  cases status with
  | throwValue err =>
    cases err with
    | object i =>
      obtain ⟨ctor,code,rest⟩ := unpack rest
      obtain ⟨_,test,eq⟩ := unpack rest
      cases eq
      exact ⟨env,v,t,i,ctor,ready,(converted ran).2.2.1,code,
        IteratorPlan.static_get (of_decide_eq_true (guarded test)) _⟩
    | _ => cases rest
  | _ => cases rest

def check (h : Memory) (c : Counters) : Option Unit :=
  guard (decide (localValue h "nextGets" = some (.primitive (.number c.gets)) ∧
    localValue h "nextCalls" = some (.primitive (.number c.calls))))

def setup (c : Counted) : Option (Env × V × Memory) :=
  let h := setLocal initial "nextGets" true (.primitive (.number c.start.gets))
  let h := setLocal h "nextCalls" true (.primitive (.number c.start.calls))
  getter h (some c.generated)

def counted (c : Counted) : Option Memory := do
  let (env,v,h) ← setup c
  let _ ← check h c.before
  let (w,t) ← make env h v
  let _ ← check t c.after
  let z ← toArray env t w
  let _ ← check z c.endAt
  return z

theorem snapshots {c z} (ok : counted c = some z) :
    ∃ env v h w t, setup c = some (env,v,h) ∧ check h c.before = some () ∧
      make env h v = some (w,t) ∧ check t c.after = some () ∧ toArray env t w = some z ∧
      check z c.endAt = some () := by
  obtain ⟨⟨env,v,h⟩,ready,rest⟩ := unpack ok
  obtain ⟨⟨⟩,one,rest⟩ := unpack rest
  obtain ⟨⟨w,t⟩,made,rest⟩ := unpack rest
  obtain ⟨⟨⟩,two,rest⟩ := unpack rest
  obtain ⟨u,filled,rest⟩ := unpack rest
  obtain ⟨⟨⟩,three,eq⟩ := unpack rest
  cases eq
  exact ⟨env,v,h,w,t,ready,one,made,two,filled,three⟩

def returns (expected : ObjectResult) : Option Memory := do
  let (i,h) := initial.allocate object
  let (w,t) ← make {} h (.object i)
  let (.object result,z) ← request {} w t .leave [] | none
  let o ← z.node result
  guard (o.own valueKey).isSome
  guard (decide (staticRead z result valueKey = some (.primitive expected.value)))
  guard (decide (staticRead z result doneKey = some (flag expected.done)))
  return z

theorem missing_result {expected z} (ok : returns expected = some z) :
    ∃ w t i o, request {} w t .leave [] = some (.object i,z) ∧ z.node i = some o ∧
      (o.own valueKey).isSome = true ∧
      Get (call {}) z i valueKey (.object i) z.nodes.length (.normal (.primitive expected.value),z) ∧
      Get (call {}) z i doneKey (.object i) z.nodes.length (.normal (flag expected.done),z) := by
  obtain ⟨⟨w,t⟩,_,rest⟩ := unpack ok
  obtain ⟨⟨v,u⟩,ran,rest⟩ := unpack rest
  cases v with
  | object i =>
    obtain ⟨o,node,rest⟩ := unpack rest
    obtain ⟨_,own,rest⟩ := unpack rest
    obtain ⟨_,one,rest⟩ := unpack rest
    obtain ⟨_,two,eq⟩ := unpack rest
    cases eq
    exact ⟨w,t,i,o,ran,node,guarded own,IteratorPlan.static_get (of_decide_eq_true (guarded one)) _,
      IteratorPlan.static_get (of_decide_eq_true (guarded two)) _⟩
  | _ => cases rest

def inherits (out : ObjectResult) (g : Source) : Option Memory := do
  let (env,v,h) := target initial (.simple out) []
  let (w,t) ← make env h v
  let proto ← IteratorShape.readPrototype t iterCtor
  let obj ← t.node w.id
  let some p := obj.prototype | none
  let parent ← t.node p
  guard (decide (parent.prototype = some proto))
  let (cls,u) ← IteratorShape.derive t
  let (.normal second,b) ← convert env cls u v | none
  let sub ← b.node second.id
  guard (decide (sub.prototype = some p))
  let (.object i,c) ← IteratorStream.instantiate b g | none
  let first ← c.node i
  let (gen,d) ← IteratorStream.instantiate c g
  let (passed,z) ← make env d gen
  let last ← z.node passed.id
  guard (decide (last.prototype = first.prototype))
  return z
end JsProof.Test262.IteratorFrom
