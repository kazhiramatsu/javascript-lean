import Test262TypedSetEffectsObserve

/-!
The same source execution serves every available target element
and mutable factory. Each selected representation supplies both the
final bytes and those observed from inside getters.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetEffects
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


open TypedSetGate (isBig)
open TypedSetGate.Id (first obj thrower valueOf)
open TypedSetStore (Edit Edits image)
open TypedSetGate.Read (create literal endOf)
open TypedStaticStore (record)
open TypedArrays (Capacity)
open TypedArrayBrands (enter)

def evaluate (p : Program) :=
  TypedArrays.Transfer.run p.context (ops p) 36 (initial p) .start

def check (cut : Bool) (p : Program) :=
  decide (p.family ≠ .all ∧ p.late = cut) &&
    match evaluate p with
    | none => false
    | some z => acceptable p z && TypedSetStore.admitted p.family p.initial z.heap.extra.edits

def verify := check false

structure Concrete (p : Program) (z : End State) (e : Element) (f : Factory) : Prop where
  receiver : TypedSetStore.Representative (ops p) p.initial.length e f
  transfer : TypedSetStore.Concrete p.initial z.heap.extra.edits e f
  post : z.heap.extra.detached = true →
    let l := TypedStaticStore.layout p.initial.length e f
    TypedArraySetup.Detached l (p.initial.length*e.bytes) ∧
      enter (l.store .detached) target [] .byteLength = some (.returned (number 0)) ∧
      enter (l.store .detached) target [] .byteOffset = some (.returned (number 0)) ∧
      enter (l.store .detached) target [] .length = some (.returned (number 0))

inductive All (p : Program) (z : End State) (half : Bool) : List Factory → Prop
  | done : All p z half []
  | next : Visits (Concrete p z · f) (p.family.elements half) →
      All p z half fs → All p z half (f::fs)

structure Executed (p : Program) (z : End State) : Prop where
  run : Runs p.context (ops p) (initial p) .start z
  observed : Observed p z
  complete : ∀ flags : Features, ∀ half, All p z half (factories .mutable flags)

def Passed (cut : Bool) (p : Program) :=
  p.family ≠ .all ∧ p.late = cut ∧ ∃ z, Executed p z

variable {p : Program} {z : End State} {e : Element} {f : Factory} {half : Bool}
  {flags : Features} {cut : Bool}

theorem concrete (single : p.family ≠ .all)
    (ok : TypedSetStore.admitted p.family p.initial z.heap.extra.edits = true)
    (seen : e ∈ p.family.elements half) (selected : f ∈ factories .mutable flags) :
    Concrete p z e f := by
  have stored := TypedSetStore.concrete ok seen selected
  refine ⟨TypedSetStore.represented (hooks p) single seen stored.length,stored,?_⟩
  intro _
  let l := TypedStaticStore.layout p.initial.length e f
  have out := TypedArrayStates.post_getters (TypedArrayStates.detached l) (args:=[])
  exact ⟨TypedArraySetup.detach _ _,out.2.2.1,out.2.1,out.2.2.2.1⟩

theorem verified (ok : check cut p = true) : Passed cut p := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨single,mode⟩,ok⟩ := ok
  cases ran : evaluate p with
  | none => rw [ran] at ok;cases ok
  | some z =>
    rw [ran] at ok
    obtain ⟨answered,bytes⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨single,mode,z,TypedArrays.Transfer.sound (n:=36) ran,observed answered,
      fun flags half => ?_⟩
    have run : ∀ fs : List Factory, (∀ f ∈ fs, f ∈ factories .mutable flags) → All p z half fs := by
      intro fs allowed
      induction fs with
      | nil => exact .done
      | cons f fs ih =>
        refine .next (TypedArrayFamily.visits_iff.mpr ?_) (ih fun g hit => allowed g (.tail _ hit))
        intro e seen
        exact concrete single bytes seen (allowed f (.head _))
    exact run _ (fun _ hit => hit)

theorem Executed.snapshots {m : Observation} (valid : Executed p z)
    (concrete : Concrete p z e f) (seen : m ∈ z.heap.extra.data.observations) (le : Bool) :
    ∃ old last, TypedSetStore.Applied (record p.initial.length e f) le p.initial m.edits old ∧
      TypedSetStore.Applied (record p.initial.length e f) le p.initial z.heap.extra.edits last ∧
      ∀ pick, DataViews.Admits pick last → DataViews.Admits pick old := by
  obtain ⟨last,done⟩ := concrete.transfer.replay le
  obtain ⟨old,read,admitted⟩ := Observation.concrete (valid.observed.prior m seen) done
  exact ⟨old,last,read,done,admitted⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed false p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedSetEffects
