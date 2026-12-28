import Test262TypedSetDetachRealm

/-!
Both the original and detached projections refer to the same slots.
The direct empty receiver uses a fixed zero length even when a generic
source factory returns an auto-length view.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetDetach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open TypedArrayIndex (Sample Prepared)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Transfer (Context End Ops Runs Status Info Phase)
open TypedArrays.Species (number)
open Assign (lengthKey indexKey)

open TypedSetGate (Origin Claim Call sample secondary layout isBig Lookup lookup)
open TypedArraySetup (Request Detached)
open TypedArrays.Transfer (branded inspect inspect_iff)
open TypedArrays (Capacity Slots Observe)
open TypedSetGate.Id (typedSrc)

def Program.main (p : Program) : Sample :=
  ⟨p.family,decide (p.moment ≠ .source),false,false,p.initial⟩

def Program.pick (p : Program) (f : Factory) := if p.main.via then f else .passthrough

def Program.suitable (p : Program) :=
  p.main.check && match p.origin.typedCells with
  | some xs => (sample p.family xs).check
  | none => true

def receiver (p : Program) (e : Element) (f : Factory) :=
  p.main.request.layout e (p.pick f)

def slots (p : Program) (e : Element) (f : Factory) : Slots := fun i =>
  if i = targetId then some (receiver p e f).view
  else if i = typedSrc then
    p.origin.typedCells.map fun ys => {(layout ys e f).view with buffer:=secondary}
  else none

def capacity (p : Program) (h : Memory) (e : Element) (id n : Nat) : Capacity :=
  if h.extra.detached ∧ id = p.side then .detached else .live (n*e.bytes)

def load (p : Program) (h : Memory) (e : Element) : Observe := fun id =>
  if id = bufferId then capacity p h e targetId p.initial.length
  else if id = secondary then capacity p h e typedSrc (p.origin.typedCells.getD []).length
  else .detached

structure PreparedPair (p : Program) (e : Element) (f : Factory) : Prop where
  distinct : typedSrc ≠ targetId ∧ secondary ≠ bufferId
  main : ∀ le, ∃ mem, Prepared p.main e (p.pick f) le mem
  other : ∀ ys, p.origin.typedCells = some ys → ∀ le, ∃ mem,
    Prepared (sample p.family ys) e f le mem
  method : ∀ cap, Lookup (receiver p e f) cap
  targetDetach : Detached (receiver p e f) (p.initial.length*e.bytes)
  sourceDetach : ∀ ys, p.origin.typedCells = some ys →
    Detached (layout ys e f) (ys.length*e.bytes)

structure Realized (p : Program) (e : Element) (f : Factory) : Prop extends PreparedPair p e f where
  brand : ∀ i, (ops p).has i = branded (slots p e f) i
  observed : ∀ h i, (ops p).info h i = inspect (slots p e f) (load p h e) i

variable {p : Program} {flags : Features} {e : Element} {f : Factory} {half : Bool}

theorem prepared (ok : p.suitable = true) (seen : e ∈ p.family.elements half)
    (selected : f ∈ factories .mutable flags) : PreparedPair p e f := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  have pick : p.pick f ∈ p.main.options flags := by
    rw [Program.pick,Sample.options]
    cases p.main.via
    · rw [flags.only_passthrough];exact .head _
    exact selected
  refine ⟨⟨by decide,by decide⟩,fun le => TypedArrayIndex.prepared (s:=p.main)
    (flags:=flags) a seen pick le,?_,fun _ => TypedSetGate.lookup _ _,TypedArraySetup.detach _ _,
    fun _ _ => TypedArraySetup.detach _ _⟩
  intro ys hit le
  rw [hit] at b
  exact TypedArrayIndex.prepared (s:=sample p.family ys) (flags:=flags) b seen selected le

theorem realized (single : p.family ≠ .all) (ok : p.suitable = true)
    (seen : e ∈ p.family.elements half) (selected : f ∈ factories .mutable flags) :
    Realized p e f := by
  have pair := prepared ok seen selected
  have kind := TypedSetGate.content single seen
  refine ⟨pair,?_,?_⟩
  · intro i
    change (TypedSetGate.info p.family p.start i).isSome = (slots p e f i).isSome
    unfold TypedSetGate.info slots Program.start
    by_cases first : i = targetId
    · rw [ite_eq_left first,ite_eq_left first];rfl
    rw [ite_eq_right first,ite_eq_right first]
    by_cases second : i = typedSrc
    · rw [ite_eq_left second,ite_eq_left second]
      change (p.origin.typedCells.map _).isSome = _
      cases p.origin.typedCells <;> rfl
    rw [ite_eq_right second,ite_eq_right second];rfl
  · intro h i
    change info p h i = _
    rw [info,TypedSetGate.info]
    by_cases first : i = targetId
    · subst i
      rw [ite_eq_left rfl]
      by_cases cut : h.extra.detached ∧ targetId = p.side
      · rw [ite_eq_left cut,inspect,slots,ite_eq_left rfl]
        change none = (do
          let w := Witness.mk targetId (receiver p e f).view (load p h e bufferId)
          pure (Info.mk (← w.length) (TypedArrays.Species.big e)))
        rw [load,ite_eq_left rfl,capacity,ite_eq_left cut];rfl
      rw [ite_eq_right cut]
      apply Eq.symm
      apply inspect_iff.mpr
      obtain ⟨_,ready⟩ := pair.main true
      refine ⟨(receiver p e f).view,rfl,?_,kind⟩
      change (Witness.mk _ _ (load p h e bufferId)).length = _
      rw [load,ite_eq_left rfl,capacity,ite_eq_right cut]
      have count : p.main.request.capacity e = p.initial.length*e.bytes := by
        rw [Sample.request];cases p.main.via <;> rfl
      rw [← count]
      exact ready.length
    rw [ite_eq_right first]
    by_cases second : i = typedSrc
    · subst i
      rw [ite_eq_left rfl]
      change (if _ then none else p.origin.typedCells.map _) = _
      cases select : p.origin.typedCells with
      | none =>
        rw [inspect,slots,ite_eq_right first,ite_eq_left rfl,select]
        split <;> rfl
      | some ys =>
        by_cases cut : h.extra.detached ∧ typedSrc = p.side
        · rw [ite_eq_left cut,inspect,slots,ite_eq_right first,ite_eq_left rfl,select]
          change none = (do
            let w := Witness.mk typedSrc {(layout ys e f).view with buffer:=secondary}
              (load p h e secondary)
            pure (Info.mk (← w.length) (TypedArrays.Species.big e)))
          rw [load,ite_eq_right pair.distinct.2,ite_eq_left rfl,capacity,ite_eq_left cut];rfl
        rw [ite_eq_right cut]
        obtain ⟨_,ready⟩ := pair.other ys select true
        apply Eq.symm
        change inspect _ _ _ = some ⟨ys.length,isBig p.family⟩
        apply inspect_iff.mpr
        refine ⟨{(layout ys e f).view with buffer:=secondary},?_,?_,kind⟩
        · rw [slots,ite_eq_right first,ite_eq_left rfl,select];rfl
        · change (Witness.mk _ _ (load p h e secondary)).length = _
          rw [load,ite_eq_right pair.distinct.2,ite_eq_left rfl,capacity,ite_eq_right cut,select]
          exact ready.length
    rw [ite_eq_right second,inspect,slots,ite_eq_right first,ite_eq_right second]
    split <;> rfl
end JsProof.Test262.TypedSetDetach
