import Test262TypedSpeciesResizeRun

/-!
The source never calls makeCtorArg. A fresh direct construction
has the same slots and initialized contents as the passthrough case.
All selected numeric and BigInt constructors participate.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpeciesResize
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
open TypedSpecies (Op projected ops returned)
open Resizable (Block Resize)
open TypedArrays (View)

def direct (a : Input) : Sample := {a.sample with via:=false}

theorem direct_prepared {a : Input} {k : Element} {le mem}
    (ready : Prepared a.sample k .passthrough le mem) :
    Prepared (direct a) k .passthrough le mem := by
  have q := ready.allocated
  exact ⟨⟨q.selected,q.size,q.final,q.constructible,q.prototype,q.alignment,q.validated⟩,
    ready.length,ready.initialized,ready.host,fun _ => ⟨rfl,rfl⟩⟩

def Passed (p : Program) :=
  ∀ (flags : Features), flags.direct = [.passthrough] ∧ ∀ half le,
    Visits (fun k => ∃ mem, Prepared (direct p.source) k .passthrough le mem ∧ Rejected p k le mem)
      (p.source.family.elements half)

theorem sound {p : Program} (ok : verify p = true) : Passed p := by
  have good : p.source.valid = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  intro flags
  refine ⟨flags.only_passthrough,?_⟩
  intro half le
  apply TypedArrayFamily.visits_iff.mpr
  intro k member
  have seen : Factory.passthrough ∈ flags.direct := by
    rw [flags.only_passthrough]
    exact .head _
  have selected : Factory.passthrough ∈ p.source.sample.options flags :=
    TypedSpecies.selected p.source flags true (fun eq => by cases eq) seen
  obtain ⟨mem,ready⟩ := TypedArrayIndex.prepared (Bool.and_eq_true_iff.mp good).1
    member selected le
  exact ⟨mem,direct_prepared ready,rejected ok ready⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {raw header body : String} {ts : Tokens} {p : Program}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,parsed,sound ok⟩
end JsProof.Test262.TypedSpeciesResize
