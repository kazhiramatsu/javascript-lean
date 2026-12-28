import Test262IteratorConcatStepsCheck

/-!
GetMethod treats an inherited miss, undefined and null uniformly.
Reconstruct the close at the actual suspension point and prove that
no prior object or client state is modified by this return.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorConcatSteps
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
open IteratorConcat (Payload)
open IteratorInner (privateKey remember)
open IteratorFrom (each each_iff Executed)


def absent (h : Memory) (i : ObjectId) : Bool :=
  match search h i returnKey h.nodes.length with
  | some none => true
  | _ => false

def noMethod (h : Memory) (i : ObjectId) : Bool :=
  absent h i || decide (staticRead h i returnKey = some .undef) ||
    decide (staticRead h i returnKey = some (.primitive .null))

theorem one_of {x y : Bool} (ok : (x || y) = true) : x = true ∨ y = true := by
  cases x with
  | false => exact Or.inr ok
  | true => exact Or.inl rfl

theorem no_call {h i} (ok : noMethod h i = true) (a : Hooks Cell) :
    Assignment.Closing.Closed a h i (.normal ()) (.normal (),h) := by
  rcases one_of ok with l | r
  · rcases one_of l with miss | undef
    · unfold absent at miss
      split at miss
      next absent =>
        exact ⟨(.normal .undef,h),⟨none,search_iff.mpr absent,.absent⟩,rfl⟩
      · cases miss
    · exact ⟨_,IteratorPlan.static_get (of_decide_eq_true undef) _,rfl⟩
  · exact ⟨_,IteratorPlan.static_get (of_decide_eq_true r) _,rfl⟩

def atYield (h : Memory) : Option Record :=
  match h.extra.phase with
  | .suspendedYield r => r
  | _ => none

theorem no_forwarding {h r s a b z} (active : atYield h = some r)
    (miss : noMethod (phase h .executing) r.iterator = true)
    (returned : IteratorConcat.Asked a s h .leave b z) :
    ∃ id, z.1 = .normal (.object id) ∧
      IteratorResult.Created (phase h .completed) root .undef true id z.2 := by
  have yieldPoint : h.extra.phase = .suspendedYield (some r) := by
    unfold atYield at active
    cases e : h.extra.phase <;> rw [e] at active <;> cases active
    rfl
  have same := returned.2.1.unique (.after yieldPoint (no_call miss _))
  have last := congrArg Prod.snd same
  dsimp only at last
  rw [last]
  exact ⟨_,rfl,IteratorResult.created _ _ _ _⟩

def opened (h : Memory) (next : ObjectId) (field : Option Datum) : ObjectId × IteratorConcat.State :=
  let rest := match field with
    | none => []
    | some v => [(returnKey,Descriptor.fresh (.primitive v))]
  let (i,t) := h.allocate {prototype := some root,properties := (nextKey,.fresh (.object next))::rest}
  IteratorConcat.wrap {heap := t} (.known i)

def exercise (a : Actions) (s : Session) (h : Memory) (x : Closing) : Option Memory := do
  let (b,.normal _,t) ← ask a s h .next | none
  let r ← atYield t
  guard (noMethod (phase t .executing) r.iterator)
  let (_,z) ← ask a b t .leave
  guard (matchesExpected z x.output)
  let .normal v := z.1 | none
  return setLocal z.2 x.result false v

theorem exercised {a s h x z} (ok : exercise a s h x = some z) :
    ∃ b v t c id u, IteratorConcat.Asked a s h .next b (.normal v,t) ∧
      IteratorConcat.Asked a b t .leave c (.normal (.object id),u) ∧
      IteratorResult.Created (phase t .completed) root .undef true id u ∧
      matchesExpected (.normal (.object id),u) x.output = true ∧ z = setLocal u x.result false (.object id) := by
  obtain ⟨⟨b,exit,t⟩,first,rest⟩ := unpack ok
  cases exit with
  | normal v =>
    obtain ⟨_,active,rest⟩ := unpack rest
    obtain ⟨_,miss,rest⟩ := unpack rest
    obtain ⟨⟨c,y,u⟩,second,rest⟩ := unpack rest
    obtain ⟨_,yes,eq⟩ := unpack rest
    have ran := IteratorConcat.asked second
    obtain ⟨i,hit,fresh⟩ := no_forwarding active (guarded miss) ran
    change y = _ at hit
    cases hit
    cases eq
    exact ⟨_,_,_,_,_,_,IteratorConcat.asked first,ran,fresh,guarded yes,rfl⟩
  | _ => cases rest

def without (fn : ObjectId) (h : Memory) (x : Closing) : Option Memory := do
  let (i,t) := opened h fn x.field
  let a := extend IteratorInner.methodEffects (IteratorConcat.actions t)
  let (s,u) ← begin a t.heap [.object i]
  let b := setLocal u x.name false (.object s.id)
  guard (decide (localValue b x.name = some (.object s.id)))
  exercise a s b x

def shared (r : ObjectResult) :=
  IteratorTrace.insert initial (.action ⟨none,.step r.done r.value⟩)
end JsProof.Test262.IteratorConcatSteps
