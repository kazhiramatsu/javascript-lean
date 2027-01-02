import FlowTypedSetTablesSeries

/-! Nested helper iterations and agreement for the original input file. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetTablesComposition
open TypedSetTables
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Transfer (rawOps remote End)
open Objects.DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open TypedArrayFamily (Family Factory Features)
open Flow.Linear (Code machine expansion effect sequence fetch require)
open DataViewFlow (Trace)
open GeneratorMeta (V)
open ByteConversions (Column atIndex)
variable {h t : Bytes} {a b : Witness} {i j n m : Nat} {v : V} {le : Bool}
  {xs ys : Column} {s : Source} {f : Factory} {e : Element} {p : TypedSetTables.Program}
open TypedArrayFamily (Visits)
open TypedCtorNewComposition (expect)
open TypedTransferPlans (each)
variable {half : Bool} {fs : List Factory}

def Schedule (p : TypedSetTables.Program) (half : Bool) (fs : List Factory) :=
  let kinds := p.roster.kinds half
  Trace (TypedArrayVisits.table (fun f e => Flow.Series.compile (shapes f e) p.groups) kinds fs)
    () (TypedArrayVisits.expected kinds fs) () ∧
  ∀ f ∈ fs, ∀ e ∈ kinds, ∀ b ∈ p.groups, Observed f e b

theorem schedule_iff : Schedule p half fs ↔ All p half fs := by
  have loop : All p half fs ↔ ∀ f ∈ fs, Visits (fun e => RunsAll e f p.groups)
      (p.roster.kinds half) := by
    apply each .done _ fs
    intro x xs
    exact ⟨fun h => by cases h with | next a b => exact ⟨a,b⟩,fun h => .next h.1 h.2⟩
  unfold Schedule
  dsimp only
  rw [loop,TypedArrayVisits.all_steps]
  constructor
  · rintro ⟨ran,extra⟩ f m
    exact TypedArrayFamily.visits_iff.mpr fun e n => groups_iff.mp ⟨ran f m e n,extra f m e n⟩
  · intro ok
    have all := fun f m e n => groups_iff.mpr (TypedArrayFamily.visits_iff.mp (ok f m) e n)
    exact ⟨fun f m e n => (all f m e n).1,fun f m e n => (all f m e n).2⟩

def Checked (p : TypedSetTables.Program) :=
  Trace (expect (p.groups.isEmpty = false)) () () () ∧
  ∀ (flags : Features) (half : Bool), Schedule p half (p.policy.visits flags)

theorem checked_iff : Checked p ↔ Passed p := by
  rw [Checked,nonempty]
  exact ⟨fun ⟨live,ok⟩ => ⟨live,fun flags half => schedule_iff.mp (ok flags half)⟩,
    fun ok => ⟨ok.nonempty,fun flags half => schedule_iff.mpr (ok.complete flags half)⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedSetTables.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedSetTables.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedSetTablesComposition
