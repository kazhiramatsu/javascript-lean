import Test262IteratorConcatOpenRead

/-!
Observe exception timing. A primitive item or a missing, nullish or
non-callable method fails while preparing the list. A callable that
returns a primitive fails only on demand. A throwing getter retains
its effects and its exact exception constructor.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorConcatOpen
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
open IteratorBox.Driver (Actions)
open IteratorTrace (save sequence result)
open IteratorInner (extend mapActions)
open IteratorTrace (bump)
open IteratorBox.Driver (core byRequest property)
open Iteration.Helper (phase)
open IteratorTrace (helperProto)
open IteratorPlan (Binding)
open IteratorFrom (ObjectResult)
open IteratorTrace (reserve)
open IteratorConcat (Session initial installed begin ask)

def primitive (h : Memory) : Primitive → V × Memory
  | .literal v => (.primitive v,h)
  | .symbol =>
    let (id,t) := h.allocate {}
    (.symbol (id+1024),t)

def argument (h : Memory) : Argument → V × Memory
  | .primitive v => primitive h v
  | .plain field =>
    let (ps,t) := match field with
      | none => ([],h)
      | some v =>
        let (val,t) := primitive h v
        ([(iteratorKey,Descriptor.fresh val)],t)
    let (i,t) := t.allocate {prototype := some root,properties := ps}
    (.object i,t)

def rejected (a : Actions) (h : Memory) (vs : List V) (err : String) : Option Memory := do
  guard (installed h)
  let (exit,t) ← Iteration.Concat.prepare (core a) Symbols.Constant.iterator.id h vs
  guard (!(data t).invalid)
  guard (IteratorTrace.found t (some err) (exit.map (fun _ => .undef)))
  return t

theorem rejected_at_get {a h vs err z} (ok : rejected a h vs err = some z) :
    installed h = true ∧ (data z).invalid = false ∧
      ((Iteration.Concat.Prepared (core a) Symbols.Constant.iterator.id h vs (.typeError,z) ∧
         err = "TypeError") ∨
        ∃ i ctor, Iteration.Concat.Prepared (core a) Symbols.Constant.iterator.id h vs
          (.throwValue (.object i),z) ∧ IteratorPlan.initial.extra.errors.lookup err = some ctor ∧
          Get IteratorTrace.call z i (key "constructor") (.object i) z.nodes.length
            (.normal (.object ctor),z)) := by
  obtain ⟨_,slot,rest⟩ := unpack ok
  obtain ⟨⟨exit,t⟩,ran,rest⟩ := unpack rest
  obtain ⟨_,valid,rest⟩ := unpack rest
  obtain ⟨_,yes,eq⟩ := unpack rest
  cases eq
  refine ⟨guarded slot,IteratorTrace.false_of_guard valid,?_⟩
  have hit := guarded yes
  cases exit with
  | typeError => exact .inl ⟨Iteration.Concat.prepare_iff.mp ran,
      Option.some.inj (of_decide_eq_true hit)⟩
  | throwValue v =>
    cases v with
    | object id =>
      obtain ⟨ctor,lookup,read⟩ := IteratorTrace.constructor_observed
        (h := z) (x := err) (i := id) hit
      exact .inr ⟨_,_,Iteration.Concat.prepare_iff.mp ran,lookup,read⟩
    | _ => cases hit
  | normal => cases hit

def invalid (h : Memory) (arg : Argument) : Option Memory :=
  let (v,t) := argument h arg
  rejected IteratorInner.methodEffects t [v] "TypeError"

def bound (callee owner : ObjectId) (v : V) : Actions :=
  ⟨fun _ i => i == callee,
   fun _ self args h => do
     guard (decide (self = .object owner) && args.isEmpty)
     return (.normal v,h)⟩

def wrapper (h : Memory) (p : Primitive) : Actions × ObjectId × Memory :=
  let (v,t) := primitive h p
  let (f,u) := t.allocate func
  let (i,z) := u.allocate {prototype := some root,properties := [(iteratorKey,.fresh (.object f))]}
  (bound f i v,i,z)

def openError (h : Memory) (p : Primitive) : Option Memory := do
  let (a,i,t) := wrapper h p
  let (s,u) ← begin a t [.object i]
  let (_, .typeError,z) ← ask a s u .next | none
  return z

theorem rejected_on_demand {h p z} (ok : openError h p = some z) :
    ∃ a i t s u next, wrapper h p = (a,i,t) ∧ begin a t [.object i] = some (s,u) ∧
      IteratorConcat.Asked a s u .next next (.typeError,z) := by
  obtain ⟨⟨s,u⟩,began,rest⟩ := unpack ok
  obtain ⟨⟨next,exit,t⟩,ran,eq⟩ := unpack rest
  cases exit with
  | typeError => cases eq;exact ⟨_,_,_,_,_,_,rfl,began,IteratorConcat.asked ran⟩
  | _ => cases eq

def freshThrowing (h : Memory) : Option Response := do
  let t ← bump h (some "getIterator")
  let (fn,u) := IteratorTrace.insert t (.action ⟨none,.raise "Test262Error"⟩)
  return (.normal (.object fn),u)

theorem getter_count {h out} (ok : freshThrowing h = some out) :
    ∃ t fn, bump h (some "getIterator") = some t ∧ t.node fn = none ∧
      out.1 = .normal (.object fn) ∧
      (data out.2).methods.lookup fn = some (.action ⟨none,.raise "Test262Error"⟩) := by
  obtain ⟨t,changed,eq⟩ := unpack ok
  cases eq
  refine ⟨_,_,changed,t.allocate_fresh {},rfl,?_⟩
  change ((t.nodes.length,IteratorTrace.Code.action ⟨none,.raise "Test262Error"⟩)::
    (data t).methods).lookup t.nodes.length = _
  have same : (t.nodes.length == t.nodes.length) = true := Nat.beq_refl _
  rw [List.lookup_cons,same]

def getter (h : Memory) (count : Bool) : Actions × V × Memory :=
  let (g,t) := h.allocate func
  let (id,u) := t.allocate {prototype := some root,properties :=
    [(iteratorKey,.accessor (some g) none true true)]}
  let code : Actions := ⟨fun _ i => i == g, fun _ self args z => do
    guard (decide (self = .object id) && args.isEmpty)
    if count then freshThrowing z else some (IteratorTrace.raise z "Test262Error")⟩
  (code,.object id,u)

def raised : Option Memory :=
  let (a,i,t) := getter initial false
  rejected a t [i] "Test262Error"

def checked (n : Number) (before : Datum) (middle : Primitive) : Option (Actions × List V × Memory) := do
  let (a,i,t) := getter (setLocal initial "getIterator" true (.primitive (.number n))) true
  let (b,j,u) := getter t false
  guard (decide (localValue u "getIterator" = some (.primitive before)))
  let (p,v) := primitive u middle
  return (extend a (extend b IteratorInner.methodEffects),[i,p,j],v)

def order (n : Number) (before after : Datum) (middle : Primitive) : Option Memory := do
  let (a,xs,t) ← checked n before middle
  let z ← rejected a t xs "TypeError"
  guard (decide (localValue z "getIterator" = some (.primitive after)))
  return z

theorem ordered {n before after middle z} (ok : order n before after middle = some z) :
    ∃ a xs t, checked n before middle = some (a,xs,t) ∧ rejected a t xs "TypeError" = some z ∧
      localValue z "getIterator" = some (.primitive after) := by
  obtain ⟨⟨a,xs,t⟩,init,rest⟩ := unpack ok
  obtain ⟨_,ran,rest⟩ := unpack rest
  obtain ⟨_,yes,eq⟩ := unpack rest
  cases eq
  exact ⟨_,_,_,init,ran,of_decide_eq_true (guarded yes)⟩
end JsProof.Test262.IteratorConcatOpen
