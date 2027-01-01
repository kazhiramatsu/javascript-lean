import FlowTypedSpeciesRegionArgsCall
import FlowTypedSpeciesVisits

/-! The reference and the padded alternative share the same input and
initial heap. Each prefix factory succeeds on every participating type,
then the first resizable view fails at the length assertion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedSpeciesRegionArgsComposition
open TypedSpecies (Memory Began Failure original initial)
open TypedSpecies (customId resultId projected ops selection sourceBuffer outputBuffer)
open TypedSpeciesRegionArgs
open TypedArraySetup (tracks)
open Objects.TypedArrays (validate)
open Objects.DataViews (Bytes)
open Objects.SpeciesConstructor (Selected)
open TypedSpeciesComposition (Code allocate_iff)
open Objects (Heap Object Key Descriptor)
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Species (Arguments Produced)
open TypedArrayFamily (Factory Features Visits visits_iff)
open TypedArrayIndex (Prepared)
open Flow.Linear (machine expansion effect fetch require)
open GeneratorMeta (V)
variable {a : TypedSpecies.Input} {k : Element} {f : Factory} {le : Bool}
  {mem : Objects.DataViews.Bytes} {h t : Memory}
open Objects.ArrayCallback (Trail)
open TypedCallback (Log Call)

variable {n : Nat} {extra : Bool} {out : Objects.Completion V} {p : TypedSpeciesRegionArgs.Program}

structure Compared (p : TypedSpeciesRegionArgs.Program) (k : Element) (f : Factory) : Prop where
  inputs : Requested p.source k f p.expectedLength
  standard : Recorded p.source k f p.expectedLength false (.normal .undef)
  contrast : Recorded p.source k f p.expectedLength true (alternative f)

theorem compared_iff : Compared p k f ↔ Verdict p k f := by
  constructor
  · intro c
    obtain ⟨built,checked⟩ := (recorded_iff c.inputs).mp c.standard
    obtain ⟨padded,ended⟩ := (recorded_iff c.inputs).mp c.contrast
    exact ⟨c.inputs,built,checked,padded,ended⟩
  · intro v
    exact ⟨v.inputs,(recorded_iff v.inputs).mpr ⟨v.standardCall,v.passed⟩,
      (recorded_iff v.inputs).mpr ⟨v.alternativeCall,v.contrast⟩⟩

def First (p : TypedSpeciesRegionArgs.Program) (iter half le : Bool) :=
  TypedSpeciesComposition.Factories p.source (fun k f _ _ =>
    Compared p k f ∧ alternative f = .normal .undef) half le (fixedPrefix iter) ∧
  ∃ k rest mem, p.source.family.elements half = k::rest ∧
    TypedFill.Initialized p.source.sample k .resizable le mem ∧ Compared p k .resizable ∧
    alternative .resizable = .throwValue TypedSpecies.error

theorem first_iff {iter half : Bool} :
    First p iter half le ↔ Stopped p iter half le := by
  unfold First Stopped
  apply and_congr
  · exact TypedSpeciesComposition.factories_iff fun _ _ _ _ _ => and_congr compared_iff Iff.rfl
  · constructor
    · rintro ⟨k,rest,bytes,head,ready,v,stop⟩
      exact ⟨k,rest,bytes,head,TypedFill.initialized_iff.mp ready,compared_iff.mp v,stop⟩
    · rintro ⟨k,rest,bytes,head,ready,v,stop⟩
      exact ⟨k,rest,bytes,head,TypedFill.initialized_iff.mpr ready,compared_iff.mpr v,stop⟩

def Passed (p : TypedSpeciesRegionArgs.Program) :=
  TypedSpeciesRegistration.Registered ∧
  TypedSpeciesComposition.Complete p.source (fun k f _ _ => Compared p k f) false ∧
    ∀ iter half le, First p iter half le

theorem passed_iff : Passed p ↔ TypedSpeciesRegionArgs.Passed p := by
  unfold Passed TypedSpeciesRegionArgs.Passed
  refine and_congr TypedSpeciesRegistration.registered_iff (and_congr ?_ ?_)
  · exact TypedSpeciesComposition.complete_iff fun _ _ _ _ _ => compared_iff
  · exact ⟨fun runs i c b => first_iff.mp (runs i c b),fun runs i c b => first_iff.mpr (runs i c b)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedSpeciesRegionArgs.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,passed_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,passed_iff.mpr x⟩⟩

theorem passBoth {raw header body : String} {ts : TypedSpeciesRegionArgs.Tokens}
    {p : TypedSpeciesRegionArgs.Program}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (strict : Bool) : Pass strict (script strict raw) :=
  pass_iff.mpr (TypedSpeciesRegionArgs.passBoth bind comment lex parsed ok strict)

end JsProof.Test262.TypedSpeciesRegionArgsComposition
