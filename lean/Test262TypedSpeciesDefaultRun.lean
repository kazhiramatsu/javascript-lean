import Test262TypedSpeciesDefaultTransfer

/-!
Describe a completed typed species call. A default selection must
return the intrinsic constructor. Only after constructing and validating
the result may map visit a source cell. Filter instead writes from
the list already collected. No view is detached during these operations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpeciesDefault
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

open DataViews (Bytes zeros)

def transfers (a : Input) : TypedSpecies.Op → Bool
  | .filter d => match kept a d with
    | some xs => transferable a.family xs
    | _ => false
  | .map d => match mapped a d with
    | some xs => transferable a.family xs
    | _ => false
  | .slice | .subarray => true

def run (a : Input) (auto : Bool) (op : TypedSpecies.Op) (h : Memory) :
    Option Memory := do
  let _ ← request a auto op
  let (.normal id,t) ← SpeciesConstructor.run selection h 0 | none
  guard (decide (id = 2))
  guard (transfers a op)
  return t

inductive Initialized (a : Input) (k : Element) (f : Factory) (le : Bool) (mem : Bytes) :
    TypedSpecies.Op → Witness → Prop where
  | map : Mapped a d k f le mem xs →
      xs.length = a.cells.length → Writes (fresh k xs.length) le 0 xs zeros last →
      Initialized a k f le mem (.map d) (fresh k xs.length)
  | filter : TypedSpecies.Filtered a d k f le mem xs →
      Writes (fresh k xs.length) le 0 xs zeros last →
      Initialized a k f le mem (.filter d) (fresh k xs.length)
  | slice : (∀ i, i < a.cells.length*k.bytes →
        clone mem (a.cells.length*k.bytes) outputBuffer i = mem TypedArrayStates.bufferId i) →
      (∀ i, clone mem (a.cells.length*k.bytes) TypedArrayStates.bufferId i =
        mem TypedArrayStates.bufferId i) →
      Initialized a k f le mem .slice (fresh k a.cells.length)
  | subarray :
      Initialized a k f le mem .subarray {original a k f with id:=resultId}

structure Completed (a : Input) (k : Element) (f : Factory) (le : Bool) (mem : Bytes)
    (op : TypedSpecies.Op) (h t : Memory) : Prop where
  lookup : TypedSpecies.Inherited (a.sample.request.layout k f) op
  species : ∃ args,
    Began a k f le mem op args ∧
    Native (original a k f) args (native (original a k f) args) ∧
    Produced (returned 2 args (native (original a k f) args) id)
      (original a k f) args h (.normal (native (original a k f) args),t) ∧
    Initialized a k f le mem op (native (original a k f) args)

variable {a : Input} {k : Element} {f : Factory} {le : Bool} {mem : Bytes} {h t : Memory}
  {op : TypedSpecies.Op} {args : Arguments}

theorem transferred {xs : Column} (includes : k ∈ a.family.elements true)
    (ok : transferable a.family xs = true) (le : Bool) :
    ∃ last, Writes (fresh k xs.length) le 0 xs zeros last :=
  writes ((Values.checked_all _ _).mp ok k includes) le 0 zeros

theorem initialized (good : a.valid = true) (includes : k ∈ a.family.elements true)
    (ready : Prepared a.sample k f le mem) (start : request a (TypedArraySetup.tracks f) op = some args)
    (ok : transfers a op = true) : Initialized a k f le mem op (native (original a k f) args) := by
  cases op with
  | filter d =>
    obtain ⟨xs,keep,last⟩ := unpack start
    cases last
    rw [transfers,keep] at ok
    obtain ⟨_,writes⟩ := transferred includes ok le
    exact .filter (TypedSpecies.filtered good ready keep) writes
  | map d =>
    cases start
    rw [transfers] at ok
    cases got : mapped a d with
    | none => rw [got] at ok;cases ok
    | some xs =>
      rw [got] at ok
      obtain ⟨_,writes⟩ := transferred includes ok le
      have done := mapping good ready got
      have size : xs.length = a.cells.length := by
        obtain ⟨_,_,_,_,size,_⟩ := done
        exact size
      change Initialized a k f le mem (.map d) (fresh k a.cells.length)
      rw [← size]
      exact .map done size writes
  | slice =>
    cases start
    exact .slice (copied _ _).1 (copied _ _).2
  | subarray => cases start;exact .subarray

theorem completed (good : a.valid = true) (includes : k ∈ a.family.elements true)
    (ready : Prepared a.sample k f le mem)
    (done : run a (TypedArraySetup.tracks f) op h = some t) :
    Completed a k f le mem op h t := by
  obtain ⟨args,request,rest⟩ := unpack done
  obtain ⟨⟨choice,u⟩,selected,rest⟩ := unpack rest
  cases choice with
  | normal id =>
    obtain ⟨_,same,rest⟩ := unpack rest
    obtain ⟨_,works,tail⟩ := unpack rest
    have eq := of_decide_eq_true (guarded same)
    subst id
    cases tail
    have began := TypedSpecies.began good ready request
    exact ⟨TypedSpecies.lookup _ _,args,began,native_shape began,
      produced (SpeciesConstructor.run_iff.mp selected) (enough ready began) id,
      initialized good includes ready request (guarded works)⟩
  | _ => cases rest
end JsProof.Test262.TypedSpeciesDefault
