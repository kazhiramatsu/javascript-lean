import Test262TypedSpeciesIdentityRead

/-!
Species selection, constructor calls, identity and content type.
An existing typed array is constructed before installing the closure.
The minimum-size and Number versus BigInt tests apply to the returned
object even when it has a different element kind.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpeciesIdentity
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)
open TypedCallback (Call Check Query)
open TypedCallback.Read (family named finish raises simple same method checks logInit
  expected binding index logTest ret close)

open TypedArrays.Species (Arguments Produced)
open TypedArrayStates (Layout)
open TypedArrayFamily (Family)
open TypedCallback (Parts compatible)
open TypedCallback.Read (nat create)
open SpeciesConstructor (ctorKey Selected)
open TypedArrays (Witness)
open TypedSpecies (Input Memory Edit Site Failure Changed Began Complete request kept
  sourceBuffer outputBuffer resultId original selection initial)
open TypedSpecies.Read (ctor box species define input literal endAll endPass)
open TypedArrays.Species (Sufficient)
open TypedSpecies (customId symbol)
open TypedArraySetup (tracks)
open TypedArrays.Species (number)
open TypedSpeciesRegionArgs (capture stored installed)
open TypedSpeciesDefault (fresh fresh_length emit produced transferable Writes returned)
open DataViews (Bytes zeros)
open TypedSpeciesCount (Operation Body Applied image computed collected Collected Created
  callArgs map_length blank Copied copyWindow copied)
open TypedArrayIndex (Filled exactCell)
open TypedSpeciesRegionArgs (sliced sliced_length)

open TypedArrays.Species (big)
open TypedSpeciesRegionArgs (receiverId observed)

def Destination.log : Destination → Nat
  | .counted n => n
  | .existing _ => 0

def Destination.length (needed : Nat) : Destination → Nat
  | .counted _ => needed
  | .existing xs => xs.length

def Destination.call (d : Destination) (args : TypedArrays.Species.Arguments)
    (extra : Bool) (h : Memory) : Memory :=
  let t := capture (observed extra args) h
  match d with
  | .counted _ => {t with extra:={t.extra with counter:=t.extra.counter+1}}
  | .existing _ => t

def Destination.checked : Destination → Bool
  | .counted n => decide (n = 1)
  | .existing _ => true

structure Returned (a : Input) (k : Element) (f : Factory) (d : Destination)
    (args : TypedArrays.Species.Arguments) (w : Witness) (extra : Bool) : Prop where
  output : Produced (returned customId args w (d.call args extra))
    (original a k f) args stored (.normal w,d.call args extra stored)
  identity : w.id = resultId
  distinct : w.id ≠ receiverId
  event : (d.call args extra stored).extra.calls =
    [⟨customId,.object receiverId,observed extra args⟩]
  count : (d.call args extra stored).extra.counter = d.log

theorem producedResult (a : Input) (k : Element) (f : Factory) (d : Destination)
    (args : TypedArrays.Species.Arguments) (w : Witness) (extra : Bool)
    (ok : d.checked = true) (slot : w.id = resultId) (valid : Sufficient k args w) :
    Returned a k f d args w extra := by
  refine ⟨produced (src:=original a k f) (dst:=w) installed.chosen valid _,slot,?_,?_,?_⟩
  · rw [slot];decide
  · cases d <;> rfl
  · cases d with
    | existing => rfl
    | counted n => exact (of_decide_eq_true (show decide (n = 1) = true from ok)).symm

def Destination.combine (xs : Column) : Destination → Column
  | .counted _ => xs
  | .existing previous => replace xs previous

def Destination.kind (family : Family) (k : Element) (byCallback : Bool) :
    Destination → Element
  | .counted _ => k
  | .existing _ => if byCallback then different family k else baseKind family

def Destination.canWrite (k target : Element) (xs : Column) (d : Destination) :=
  decide (big target = big k) && xs.all (exactCell target) &&
    match d with
    | .counted _ => true
    | .existing init => decide (xs.length ≤ init.length) && init.all (exactCell target)

def Destination.accepts (family : Family) (byCallback : Bool)
    (d : Destination) (xs ys : Column) :=
  d.checked && decide (d.combine xs = ys) &&
    (family.elements true).all (fun k => d.canWrite k (d.kind family k byCallback) xs)

inductive Stored (target : Element) (le : Bool) (mem : Bytes) (xs : Column) :
    Destination → Witness → Bytes → Prop where
  | freshData : Filled (fresh target xs.length) le 0 xs (blank mem) post →
      Stored target le mem xs (.counted n) (fresh target xs.length) post
  | previous : Filled (fresh target prior.length) le 0 prior (blank mem) start →
      Filled (fresh target prior.length) le 0 xs start post →
      Stored target le mem xs (.existing prior) (fresh target prior.length) post

def Written (a : Input) (k : Element) (f : Factory) (le : Bool) (mem : Bytes)
    (d : Destination) (byCallback : Bool) (args : TypedArrays.Species.Arguments)
    (xs ys : Column) : Prop :=
  let target := d.kind a.family k byCallback
  let w := fresh target (d.length xs.length)
  Returned a k f d args w false ∧
    ∃ post, Stored target le mem xs d w post ∧ Observed w le post ys

theorem written {a : Input} {k : Element} (f : Factory) (le : Bool) (mem : Bytes)
    {byCallback : Bool} {d : Destination} {xs ys : Column} {args : TypedArrays.Species.Arguments}
    (member : k ∈ a.family.elements true) (exactSize : args.minimum = xs.length)
    (ok : d.accepts a.family byCallback xs ys = true) :
    Written a k f le mem d byCallback args xs ys := by
  obtain ⟨both,all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨counter,result⟩ := Bool.and_eq_true_iff.mp both
  have eq := of_decide_eq_true result
  subst ys
  have here := (Values.checked_all _ _).mp all k member
  obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp here
  obtain ⟨same,bits⟩ := Bool.and_eq_true_iff.mp first
  have sameType := of_decide_eq_true same
  cases d with
  | counted n =>
    obtain ⟨t,filled,got⟩ := carry bits le mem
    refine ⟨producedResult _ _ _ _ _ _ _ counter rfl ?_,t,.freshData filled,got⟩
    exact ⟨⟨_,fresh_length ..,Nat.le_of_eq exactSize⟩,sameType⟩
  | existing init =>
    obtain ⟨bound,start⟩ := Bool.and_eq_true_iff.mp last
    have fits := of_decide_eq_true bound
    obtain ⟨t,u,prior,over,got⟩ := update start bits fits le mem
    refine ⟨producedResult _ _ _ _ _ _ _ counter rfl ?_,u,.previous prior over,got⟩
    exact ⟨⟨_,fresh_length ..,exactSize.symm ▸ fits⟩,sameType⟩
end JsProof.Test262.TypedSpeciesIdentity
