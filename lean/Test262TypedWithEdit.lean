import Test262TypedWithEditMachine
import Test262TypedMutation

/-!
The source after valueOf, not its stale pre-conversion contents, supplies
every non-replaced cell of the copy. The source assertion observes the
same bytes, in every realization of the history.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWithEdit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes History Encoding Update Admits replay)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same raises finish)
open TypedArrays.Replacement (Plan Checked plan)
open TypedColumn (normalize Writes Normalized)
open TypedSetGate (isBig)
open TypedSetStore (Edit Edits Applied Concrete Memory Hooks State image recordEdit)
open TypedStaticStore (record)
open TypedArrayStates (targetId)
open TypedWith (Image Copied input)
open TypedSameType (Independent)
open TypedSpan (Every every)

open TypedMutation (Changed)
open TypedArraySetup (factories)

def original (p : Program) (e : Element) (f : Factory) := record p.initial.length e f

structure Run (p : Program) (k : Nat) (e : Element) (f : Factory) (le : Bool)
    (prior log : History) : Prop where
  changed : Changed (original p e f) le p.initial [] p.edit prior log
  key : TypedSearch.KeyProof p.write
  location : TypedArrayIndex.Valid (original p e f) (.ofNat p.write) p.write
  returned : ∀ pick, Admits pick log →
    let a := Snapshot.mk (original p e f) le (replay pick log)
    Image a p.final ∧ Copied a p.initial.length k p.replacement p.result

structure Visited (p : Program) (k : Nat) (e : Element) (f : Factory) : Prop where
  built : TypedArraySetup.Built (.via p.initial.length) e f
  method : ∀ cap, TypedRange.Lookup "with" TypedWith.method (TypedStaticStore.layout p.initial.length e f) cap
  complete : ∀ le, ∃ prior log, Run p k e f le prior log

structure Passed (p : Program) : Prop where
  single : p.family ≠ .all
  write_ok : write p start = some (.normal (),p.post)
  callback : (coerce p).call start (.object 2) (.object 1) [] =
    some (.normal (.primitive p.replacement),p.post)
  once : p.post.extra.edits = [p.edit]
  answers : ∃ k, Selected p k ∧ ∀ flags : Features, ∀ half,
    Every (fun f => Visits (fun e => Visited p k e f) (p.family.elements half))
      (factories .mutable flags)

variable {p : Program} {k : Nat} {e : Element} {f : Factory} {half : Bool} {flags : Features}

theorem visited (result : Selected p k) (final : p.final = image p.initial [p.edit])
    (stored : TypedSetStore.admitted p.family p.initial [p.edit] = true)
    (ctor : e ∈ p.family.elements half) (visit : f ∈ factories .mutable flags) : Visited p k e f := by
  have ok := TypedSetStore.concrete stored ctor visit
  have short := (TypedSetStore.each stored ctor).1
  have full := ((Family.admitted p.family e true).mpr
    ⟨((Family.admitted _ _ _).mp ctor).1,.inl rfl⟩)
  have sep : Independent (original p e f) p.initial.length :=
    ⟨show TypedArrayStates.targetId ≠ TypedSpecies.resultId from by decide,
     show TypedArrayStates.bufferId ≠ TypedSpecies.outputBuffer from by decide⟩
  refine ⟨ok.allocated,fun _ => TypedWith.lookup _ _,fun le => ?_⟩
  obtain ⟨log,done⟩ := ok.replay le
  obtain ⟨prior,edit⟩ := TypedMutation.change done
  have inside : p.write < p.initial.length := edit.in_bounds
  have key := TypedSearch.key_proof (Nat.lt_of_lt_of_le inside short)
  refine ⟨prior,log,edit,key,key.valid _ _ ok.length inside,fun pick used => ?_⟩
  have after : Image ⟨original p e f,le,replay pick log⟩ p.final := by
    rw [final];exact (edit.reads pick used).2
  exact ⟨after,TypedWith.copied after short sep (result.output e full)⟩

theorem verified (ok : verify p = true) : Passed p := by
  obtain ⟨⟨⟨one,final,put⟩,stored⟩,selectedOk⟩ := verifiedParts ok
  obtain ⟨k,result⟩ := selected selectedOk
  exact ⟨one,put,invoked put,rfl,k,result,fun _ _ => every fun _ mem =>
    TypedArrayFamily.visits_iff.mpr fun _ ctor => visited result final stored ctor mem⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedWithEdit
