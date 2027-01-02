import FlowTypedImmutableSpeciesResult
import FlowTypedImmutableFreeze
import FlowTypedImmutableVisits

/-! Revisit every enabled source factory in the immutable-enabled
environment. Its input representation and both post-constructor
traces are certified in Trial for this exact element type. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ImmutableSpeciesFlow
open TypedImmutableSpecies (Event Method Memory point receiver plan answer filtered collected
  getter rangeOps query cut sliced Before requesting)
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Immutable (World Access)
open Flow.Linear (Code effect machine fetch)
open Flow (Runs)
open DataViewFlow (Trace)
open Values (Datum)
open ByteConversions (Column)
open TypedImmutableGate (full)
open TypedArrayIndex (Snapshot)
open TypedArrayFamily (Factory Features Family)
variable {a : Snapshot} {e : Element} {op : Method} {w : World} {f : Factory}
  {h t : Memory} {u v : TypedImmutableSpecies.State} {n : Nat} {x y : Datum} {le : Bool}
  {xs ys : Column} {p : TypedImmutableSpecies.Program}
open ImmutableTrial (convert freeze)
open TypedImmutableSpecies (Tokens lexAll parse verify)

def columns (p : TypedImmutableSpecies.Program) (le : Bool) (e : Element) : Code Unit Unit :=
  (convert e p.input).bind fun _ =>
    (convert e p.output).bind fun ys =>
      (freeze e le ys).bind fun _ => .done ()

theorem columns_run (ok : Trial p le f e) : Trace (columns p le e) () () () := by
  obtain ⟨_,_,_,_,_,_,xs,ys,_,_,ready,_⟩ := ok
  obtain ⟨_,move,_⟩ := ImmutableTrial.frozen ready
  exact Flow.VM.execution_iff.mpr <| Runs.bind_iff.mpr
    ⟨_,_,Flow.VM.execution_iff.mp xs.1,Runs.bind_iff.mpr
    ⟨_,_,Flow.VM.execution_iff.mp ys.1,Runs.bind_iff.mpr ⟨_,_,Flow.VM.execution_iff.mp move,.done⟩⟩⟩

def Checked (p : TypedImmutableSpecies.Program) :=
  ∀ (flags : Features), flags.immutable = true → ∀ f ∈ flags.factories,
    ∀ le enabled, ImmutableTrial.Visit (columns p le) (Trial p le f) enabled

theorem checked_iff : Checked p ↔ TypedImmutableSpecies.Passed p := by
  have row (le : Bool) (f : Factory) (enabled : Bool) :
      ImmutableTrial.Visit (columns p le) (Trial p le f) enabled ↔
        TypedArrayFamily.Visits (TypedImmutableSpecies.Ran p le f) (Family.all.elements enabled) :=
    ImmutableTrial.visit_exact (fun _ => trial_iff) (fun _ => columns_run)
  exact ⟨fun h flags base f ok le use => (row le f use).mp (h flags base f ok le use),
    fun h flags base f ok le use => (row le f use).mpr (h flags base f ok le use)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedImmutableSpecies.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedImmutableSpecies.passBoth bind comment lex read checked mode)

end JsProof.Test262.ImmutableSpeciesFlow
