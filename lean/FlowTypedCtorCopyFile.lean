import FlowTypedCtorCopyDonor
import FlowTypedCtorCopyRoster

/-! One source construction per outer activation, followed by the
complete inner table with the same witness, source bytes and byte order.
The source parser determines both rosters and assertion order. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorCopyComposition
open TypedCtorCopy
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Copy (Path Route target geometry plan plan_iff normal)
open Objects.TypedArrays.Transfer (lane rawCopy)
open Objects.DataViews (Bytes zeros)
open TypedArrayResize (format)
open TypedFill (Same)
open TypedArrayFamily (Factory Features)
open DataViewFlow (Trace)
open Flow.Linear (Code machine expansion fetch require isolate isolate_iff)
open Flow (Runs)
variable {w dst : Witness} {le : Bool} {d e : Element} {f : Factory}
  {n i : Nat} {h k s t : Bytes} {p : TypedCtorCopy.Program}
open Objects.TypedArrays.Construction (Initialized)
open TypedArrayFactoryComposition (followed required)
open TypedCtorNewComposition (executeAt executeAt_iff expect expect_iff inherited inherited_iff)
open TypedArrayFamily (address)
open TypedArrayStates (targetId bufferId)
open TypedCtorNew (parent fresh)
open TypedCtorProto (calls)
open Objects.SpeciesConstructor (ctorKey)
variable {sep empty : Bool}
open TypedCtorNew (options)
open TypedArrayVisits (table expected rosterCheck rosterCheck_iff roster_iff)
variable {flags : Features} {half : Bool}

def outer (p : TypedCtorCopy.Program) (flags : Features) (half le : Bool)
    (f : Factory) (e : Element) : Code Unit Unit :=
  (donor p e f le).bind fun image =>
    rosterCheck (trial p e f le image) (targets p half e) (options p.nested flags)

theorem outer_iff :
    Trace (outer p flags half le f e) () () () ↔ Visit p flags half le e f := by
  rw [outer,Trace,Flow.VM.execution_iff,Runs.bind_iff]
  constructor
  · rintro ⟨image,⟨⟩,built,all⟩
    obtain ⟨ready,same⟩ := donor_ready (Flow.VM.execution_iff.mpr built)
    exact ⟨ready,(rosterCheck_iff (step := trial p e f le image)
      (ok := fun d _ => Verified p e f le d) (fun _ _ => trial_iff same)).mp
      (Flow.VM.execution_iff.mpr all)⟩
  · rintro ⟨ready,all⟩
    obtain ⟨image,built,same⟩ := donor_exists ready
    exact ⟨image,(),Flow.VM.execution_iff.mp built,Flow.VM.execution_iff.mp
      ((rosterCheck_iff (ok := fun d _ => Verified p e f le d)
        (fun _ _ => trial_iff same)).mpr all)⟩

def Checked (p : TypedCtorCopy.Program) : Prop :=
  ∀ flags : Features, (p.via = true → flags.immutable = false) → ∀ half le,
    Trace (table (outer p flags half le) (p.family.elements half) (options p.via flags))
      () (expected (p.family.elements half) (options p.via flags)) ()

theorem checked_iff : Checked p ↔ Passed p := by
  unfold Checked Passed
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => roster_iff (fun _ _ => outer_iff)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedCtorCopy.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedCtorCopy.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedCtorCopyComposition
