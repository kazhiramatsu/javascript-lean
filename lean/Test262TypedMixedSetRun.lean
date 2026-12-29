import Test262TypedMixedSetAlias
import Test262TypedSetTablesRun

/-!
SetTypedArrayFromTypedArray clones the source interval logically
before either conversion. Recode reads the original bytes for each
source lane, even when the first destination write overlaps the
second source lane. The original source view need not survive intact.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedMixedSet
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedStaticStore (record)
open TypedArrayStates (bufferId targetId)
open TypedSetGate.Id (typedSrc)
open ByteConversions (Column atIndex)
open TypedArrayIndex (Snapshot Filled exactCell converted region)
open TypedArrayResize (format)
open TypedSetCopy (Contents Pair)
open TypedSetTables (Initialized Supply Policy)
open DataViews (Bytes zeros)
open TypedArrays.Species (big)
open TypedSetSameResize (OwnWrite)
open TypedSetTables (recode ops active)
open TypedArrays.Transfer (Runs remote typed_success)

def displacement (p : Input) : V := .primitive (.number (.ofNat p.index))

def after (p : Input) (e : Element) (le : Bool) : Option Bytes :=
  let h := touched p e le
  recode (source p e) (target p e .passthrough) le h 0 p.index 2 h

def nonNaN (p : Input) (e : Element) (le : Bool) :=
  match (Snapshot.mk (source p e) le (touched p e le)).value 1 with
  | .primitive x => TypedSetTables.permitted x
  | _ => false

def Result (p : Input) (e : Element) (le : Bool) (f : Factory) (last : Bytes) :=
  let s := source p e
  let d := target p e f
  Runs (remote s d (displacement p)) (ops s d le)
    ⟨[],touched p e le⟩ .start ⟨.result,.normal,⟨[],last⟩⟩

variable {p : Input} {e : Element} {f : Factory} {le : Bool} {t : Bytes}

theorem snapshot (p : Input) (e : Element) (f : Factory) (h t : Bytes) :
    active (source p e) (target p e f) h t = h := ite_eq_left rfl

theorem same_run (p : Input) (e : Element) (le : Bool) (f : Factory) :
    after p e le =
      recode (source p e) (target p e f) le (touched p e le) 0 p.index 2 (touched p e le) := by
  rfl

theorem ran (ok : candidate p = true) (pair : Aliased p e f) (success : after p e le = some t) :
    Result p e le f t := by
  rw [candidate,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨count,room⟩ := ok.1.2
  have fits : 2+p.index ≤ p.sample.length := by rw [Nat.add_comm];exact room
  have small : p.index ≤ 2^53 := Nat.le_trans (Nat.le_add_right p.index _)
    (Nat.le_trans room (by rw [count];decide))
  have actual := (same_run p e le f).symm.trans success
  exact typed_success (ctx:=remote (source p e) (target p e f) (displacement p))
    (ops:=ops (source p e) (target p e f) le) (t:=⟨[],touched p e le⟩)
    pair.views.target.object rfl (ArraySearch.trunc_nat small)
    pair.views.target.inspect pair.views.source.object pair.views.source.inspect
    fits pair.family (TypedSetTables.numeric_step pair.different actual)

def reads (e : Element) (le : Bool) (h : Bytes) : Nat → Nat → Option Column
  | _,0 => some []
  | i,n+1 => do
    let .primitive x := (Snapshot.mk (record 0 e .passthrough) le h).value i | none
    return x :: (← reads e le h (i+1) n)

theorem read_all {i n : Nat} {xs : Column} (known : reads e le t i n = some xs)
    (count : Nat) (f : Factory) : xs.length = n ∧
    ∀ j x, atIndex xs j = some x →
      (Snapshot.mk (record count e f) le t).value (i+j) = .primitive x := by
  induction n generalizing i xs with
  | zero => cases known;exact ⟨rfl,fun _ _ bad => by cases bad⟩
  | succ n ih =>
    rw [reads] at known
    cases hit : (Snapshot.mk (record 0 e .passthrough) le t).value i <;> rw [hit] at known
    case object | symbol => cases known
    case primitive y =>
      obtain ⟨tail,got,eq⟩ := unpack known
      cases eq
      obtain ⟨len,ok⟩ := ih got
      refine ⟨congrArg Nat.succ len,?_⟩
      intro j x entry
      cases j with
      | zero => cases entry;exact hit
      | succ j =>
        have result := ok j x entry
        rw [Nat.add_assoc,Nat.add_comm 1] at result
        exact result
end JsProof.Test262.TypedMixedSet
