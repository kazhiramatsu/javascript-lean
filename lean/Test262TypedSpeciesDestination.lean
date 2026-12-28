import Test262TypedSpeciesDestinationViews

/-!
Both tracking views are live after the shrink. Only the species
destination is too short. The first view keeps its byte extent and
its element count depends on the concrete constructor.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpeciesDestination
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
open TypedArrayIndex (Filled converted)
open TypedArrayResize (format codec zeroValue)
open DataViews (Bytes zeros)
open TypedSpeciesResize (stored invoked)
open TypedSpeciesResize.Read (direct)

structure Rejected (p : Program) (k : Element) (le : Bool) : Prop where
  live : Live p k le
  method : TypedSpecies.Inherited ((p.source k).sample.request.layout k .resizable) p.method.action
  schedule : Began (p.source k) k .resizable le zeros p.method.action (.size (p.count k))
  choice : Selected selection stored 0 (.normal customId,stored)
  construct : TypedSpecies.construct customId (.size (p.count k)) stored =
    some (.normal (.object resultId),invoked)
  accepted : TypedArrays.validate (TypedSpecies.slots k invoked) (fun _ => .live 0)
    (.object resultId) = .normal (projected k none)
  reason : TypedArrays.Species.check k (.size (p.count k)) (projected k none) = .typeError
  thrown : Produced (ops k) (original (p.source k) k .resizable) (.size (p.count k)) stored
    (.typeError,invoked)

theorem rejected {p : Program} {k : Element} (ok : verify p = true)
    (member : k ∈ p.family.elements true) (le : Bool) : Rejected p k le := by
  obtain ⟨bounds,all⟩ := Bool.and_eq_true_iff.mp ok
  have room := of_decide_eq_true bounds
  obtain ⟨valid,began⟩ := Bool.and_eq_true_iff.mp ((Values.checked_all _ _).mp all k member)
  obtain ⟨good,size⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨pos,bytes⟩ := of_decide_eq_true size
  have views := live room good member bytes le
  have output := TypedSpeciesResize.prepared (p:=p.destination k) room.2 k zeros
  have choice : Selected selection stored 0 (.normal customId,stored) :=
    SpeciesConstructor.run_iff.mp rfl
  have make : TypedSpecies.construct customId (.size (p.count k)) stored =
      some (.normal (.object resultId),invoked) := rfl
  refine ⟨views,TypedSpecies.lookup _ _,TypedSpecies.began good views.filled
    (of_decide_eq_true began),choice,make,output.valid,
    TypedSpecies.short_result _ _ _ pos output.length,?_⟩
  have short : TypedSpecies.insufficient (.size (p.count k)) invoked = true := decide_eq_true pos
  exact .normal choice (.normal make (Prod.ext (TypedSpecies.denied short k) rfl))

def Passed (p : Program) :=
  ∀ (flags : Features), flags.direct = [.passthrough] ∧ ∀ half le,
    Visits (fun k => Rejected p k le) (p.family.elements half)

theorem sound {p : Program} (ok : verify p = true) : Passed p := by
  intro flags
  refine ⟨flags.only_passthrough,?_⟩
  intro half le
  apply TypedArrayFamily.visits_iff.mpr
  intro k member
  have kind := ((p.family.admitted k half).mp member).1
  exact rejected ok ((p.family.admitted k true).mpr ⟨kind,.inl rfl⟩) le

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {raw header body : String} {ts : Tokens} {p : Program}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,parsed,sound ok⟩
end JsProof.Test262.TypedSpeciesDestination
