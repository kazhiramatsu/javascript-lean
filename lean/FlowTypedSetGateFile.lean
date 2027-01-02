import FlowTypedSetGateCall

/-! The same call sequence must run for each selected constructor
inside every factory invocation. A common bound is sufficient for the
entire finite table, even when its calls use different frame counts. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetGateComposition
open TypedSetGate
open Objects.TypedArrays (Element Capacity)
open Objects.TypedArrays.Transfer (End)
open TypedArrayFamily (Family Factory Features)
open TypedArrayStates (Layout targetId target bufferId)
open Flow.Linear (Code machine expansion effect sequence fetch require)
open DataViewFlow (Trace)
open GeneratorMeta (V)
variable {h t : Memory} {p : TypedSetGate.Program} {k : Family} {c : Call}
  {f : Factory} {e : Element} {z : End State}
open TypedTransferPlans (ready each paired Table table)
open TypedArrayFamily (Visits)
open TypedArraySetup (factories)
open TypedCtorNewComposition (expect expect_iff)
open TypedArrayFactoryComposition (followed)
variable {cs : List Call} {fs : List Factory} {half : Bool}

theorem sequence_iff :
    Sequence p f e cs ↔ ∀ c ∈ cs, Completed p.family p.setup e f c := by
  apply each .done _ cs
  intro x xs
  exact ⟨fun h => by cases h with | next one rest => exact ⟨one,rest⟩,
    fun h => .next h.1 h.2⟩

theorem all_iff :
    All p half fs ↔ ∀ f ∈ fs, Visits (fun e => Sequence p f e p.calls)
      (p.family.elements half) := by
  apply each .done _ fs
  intro x xs
  exact ⟨fun h => by cases h with | next one rest => exact ⟨one,rest⟩,
    fun h => .next h.1 h.2⟩

def Batch (p : TypedSetGate.Program) (half : Bool) (fs : List Factory) :=
  Table (fun n _ _ => Flow.Series.compile (run p n) p.calls)
    (fun f e => ∀ c ∈ p.calls, Geometry p.family c e f) fs (p.family.elements half)

theorem batch_iff : Batch p half fs ↔ All p half fs := by
  rw [Batch,all_iff]
  apply table
  intro f e
  exact (paired (fun _ => run_iff)).trans sequence_iff.symm

def Checked (p : TypedSetGate.Program) :=
  Trace ((expect (p.calls.isEmpty = false)).bind fun _ => expect (p.family ≠ .all)) () () () ∧
  ∀ (flags : Features) (half : Bool), Batch p half (factories .mutable flags)

theorem checked_iff : Checked p ↔ Passed p := by
  rw [Checked,followed,expect_iff,expect_iff]
  constructor
  · rintro ⟨⟨full,k⟩,all⟩
    refine ⟨?_,k,fun flags half => batch_iff.mp (all flags half)⟩
    intro empty; rw [empty] at full; cases full
  · intro ok
    refine ⟨⟨?_,ok.single⟩,fun flags half => batch_iff.mpr (ok.complete flags half)⟩
    cases hit : p.calls with
    | nil => exact False.elim (ok.nonempty hit)
    | cons => rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedSetGate.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedSetGate.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedSetGateComposition
