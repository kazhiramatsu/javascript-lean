import FlowTypedSubDetachFrame

/-! The public byteOffset reports zero after the end argument runs.
The constructor still consumes the offset saved from the original
slots. The result is quantified over all buffer factories. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSubDetachComposition
open TypedSubDetach
open TypedSpecies (sourceBuffer outputBuffer resultId customId symbol)
open TypedSpeciesDefault (fresh)
open Objects.TypedArrays (Element Witness Capacity)
open Objects.TypedArrays.Species (Arguments number)
open TypedArrayFamily (Family Factory Features)
open Flow.Linear (Code machine effect require)
open DataViewFlow (Trace)
open GeneratorMeta (V key)
open TypedIntrinsic (dispatch dispatches)
variable {p : TypedSubDetach.Program} {e : Element} {f : Factory} {n : Nat}
  {v : V} {h t : Memory}
open TypedWindowComposition (find)
open TypedTransferPlans (Direct direct_iff)

def Conditions (p : TypedSubDetach.Program) (f : Factory) (e : Element) :=
  Source e f ∧ Prepared ∧
  Trace (convert p.last (.object argument)) initial (.normal (number p.last)) (detach initial) ∧
  Trace (prepare p e) initial (.normal (window p)) (detach initial) ∧ Gone e f ∧ Created p e

theorem executed_iff :
    (Trace (find e .subarray) () () () ∧ Conditions p f e) ↔ Executed p f e := by
  constructor
  · rintro ⟨found,src,holder,endValue,saved,gone,created⟩
    exact ⟨source_iff.mp ⟨found,src⟩,installed_iff.mp holder,converted_iff.mp endValue,
      prepared_iff.mp saved,gone_iff.mp gone,(created_iff saved).mp created⟩
  · intro ok
    obtain ⟨found,src⟩ := source_iff.mpr ok.setup
    have saved := prepared_iff.mpr ok.saved
    exact ⟨found,src,installed_iff.mpr ok.property,converted_iff.mpr ok.endValue,saved,
      gone_iff.mpr ok.oldView,(created_iff saved).mpr ok.result⟩

theorem offset (ok : Conditions p f e) :
    (current e (detach initial)).byteOffset = 0 ∧
    (current e (detach initial)).view.offset = e.bytes ∧
    (arguments p e).values = expected p e := by
  obtain ⟨_,_,_,saved,gone,made⟩ := ok
  exact ⟨(gone_iff.mp gone).hidden,(gone_iff.mp gone).saved,((created_iff saved).mp made).reported⟩

def Checked (p : TypedSubDetach.Program) :=
  ∀ flags half, Direct (fun _ e => find e .subarray) (Conditions p)
    (Family.numeric.elements half) (TypedArraySetup.factories .buffers flags)

theorem checked_iff : Checked p ↔ Passed p := by
  apply forall_congr'
  intro flags
  apply forall_congr'
  intro half
  rw [direct_iff (ok:=Executed p) (fun _ _ => executed_iff)]
  exact (TypedTransferPlans.each (all:=TypedSpan.Every _) True.intro
    (fun _ _ => Iff.rfl) _).symm

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedSubDetach.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedSubDetach.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedSubDetachComposition
