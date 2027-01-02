import FlowTypedChangePreservesSerial

/-! Start the original factory-specific view once. The discarded
return value and all later assertions keep that same receiver. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChangePreservesComposition
open TypedChangePreserves
open TypedArrayFamily (Family Factory Features)
open TypedArrayIndex (Snapshot)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes Encoding Admits)
open Objects.DataViews.Fresh (commit)
open TypedChange (Action Row)
open TypedChangeComposition (Opened opened_iff Body body_iff)
open ByteConversions (Column)
open DataViewFlow (Trace)
variable {e : Element} {f : Factory} {le : Bool} {xs : Column}
  {ops : List Action} {s t : Bytes} {log : Objects.DataViews.History}
  {a : Snapshot} {r : Row} {pick : Encoding} {p : TypedChangePreserves.Program}
open TypedCtorNewComposition (acquire)
open TypedAnswerComposition (Input made_iff each_iff)
open TypedTransferPlans (Direct direct_iff)

def Visits (p : TypedChangePreserves.Program) (le : Bool) (f : Factory) (e : Element) :=
  ∃ mem, Input (source p.initial) e f le mem ∧
    Walk p.compared e f le mem (p.ignored::p.probes)

theorem visits_iff :
    (Trace (acquire e (source p.initial)) () () () ∧ Visits p le f e) ↔ VisitsAll p f le e := by
  constructor
  · rintro ⟨acquired,mem,made,walk⟩
    exact ⟨mem,made_iff.mp ⟨acquired,made⟩,walk_iff.mp walk⟩
  · rintro ⟨mem,built,steps⟩
    obtain ⟨acquired,made⟩ := made_iff.mpr built
    exact ⟨acquired,mem,made,walk_iff.mpr steps⟩

def Checked (p : TypedChangePreserves.Program) :=
  p.compared = p.initial ∧ p.probes.isEmpty = false ∧
    ∀ flags : Features, flags.immutable = false → ∀ half le,
      Direct (fun _ e => acquire e (source p.initial)) (Visits p le)
        (Family.numeric.elements half) flags.factories

theorem checked_iff : Checked p ↔ Passed p := by
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  refine forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => ?_
  rw [each_iff]
  exact direct_iff (fun _ _ => visits_iff)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedChangePreserves.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedChangePreserves.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedChangePreservesComposition
