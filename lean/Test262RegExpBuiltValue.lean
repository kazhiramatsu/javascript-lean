import Test262RegExpCoercion
import Test262RegExpObservation

/-! A fresh result stores only the original strings and the updated
ordinary heap. Recover the accepted pattern, actual conversion inputs
and the positive-zero write by inverting construction. No expected
result or source renderer participates in building the instance. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpBuilt
open Objects
open RegExpDisplay (Original Slots)
open RegExpConstructor (ready)
open RegExpCoercion (Invocation Entry Entered Prepared ops)
open RegExpModifier (Decoded)
open StringScripts (World)

structure Built where
  id : ObjectId
  code : Original
  heap : World

def Built.realm (b : Built) : StringFlags.Realm :=
  ⟨b.heap,{slots := [(b.id,b.code.flags)]}⟩

def Built.slots (b : Built) : Slots :=
  fun i => if i = b.id then some b.code else none

def Built.matcher (b : Built) := ready b.id b.code.pattern b.code.flags

theorem stored (b : Built) :
    b.slots b.id = some b.code ∧
    (∀ i, i ≠ b.id → b.slots i = none) ∧
    StringFlags.original b.realm.scope b.id = some b.code.flags := by
  refine ⟨ite_eq_left rfl,fun _ other => ite_eq_right other,?_⟩
  rw [StringFlags.original,Built.realm,List.find?_cons]
  dsimp only
  rw [show (b.id == b.id) = true from Nat.beq_refl _]
  rfl

def build (x : Invocation) : Option Built := do
  let a ← RegExpCoercion.prepare x
  let (.normal ⟨i,some s,some f⟩,u) ← a.run | none
  return ⟨i,⟨s,f⟩,u⟩

def Origin (a : Entry) (b : Built) :=
  RegExpInputs.Origin (ops a.methods) a.pattern a.flags a.heap b.matcher b.heap

structure Created (x : Invocation) (b : Built) : Prop where
  entered : ∃ a, Prepared x a ∧ Entered a (.normal b.matcher,b.heap) ∧ Origin a b
  compiled : ∃ p, Decoded ⟨b.code.pattern,some b.code.flags⟩ p
  node : b.heap.node b.id = some StringFlags.literal

theorem compiled {a : Entry} (hit : Origin a b) :
    ∃ p, Decoded ⟨b.code.pattern,some b.code.flags⟩ p := by
  obtain ⟨_,_,j,_,s,_,f,_,_,_,_,_,_,_,_,_,_,accept,_,eq⟩ := hit
  change (RegExpModifier.compile ⟨s,some f⟩).isSome = true at accept
  obtain ⟨i,⟨pattern,flags⟩,heap⟩ := b
  change ready i pattern flags = ready j s f at eq
  cases eq
  cases terms : RegExpModifier.compile ⟨s,some f⟩ with
  | none => rw [terms] at accept;cases accept
  | some p => exact ⟨p,RegExpModifier.decoded terms⟩

def create (x : Invocation) : Option Built := do
  let b ← build x
  if b.heap.node b.id = some StringFlags.literal then return b
  else none

theorem created (ok : create x = some b) : Created x b := by
  obtain ⟨r,hit,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next valid =>
    cases rest
    obtain ⟨a,first,tail⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨⟨c,h⟩,ran,done⟩ := Assign.bind_some_iff.mp tail
    cases c with
    | normal m =>
      obtain ⟨i,p,f⟩ := m
      cases p with
      | none => cases done
      | some s =>
        cases f with
        | none => cases done
        | some flags =>
          cases done
          have entry := RegExpCoercion.entered.mp ran
          have info : Origin a ⟨i,⟨s,flags⟩,h⟩ := RegExpInputs.origin entry
          exact ⟨⟨a,RegExpCoercion.prepared first,entry,info⟩,compiled info,valid⟩
    | _ => cases done
  next => cases rest

end JsProof.Test262.RegExpBuilt
