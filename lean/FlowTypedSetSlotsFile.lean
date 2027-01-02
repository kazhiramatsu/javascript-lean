import FlowTypedSetSlotsVisit

/-! Helper order, the final getter count and the original source binding. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetSlotsComposition
open TypedSetSlots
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
  {xs ys : Column} {f : Factory} {e : Element} {p : TypedSetSlots.Program}
open TypedStaticStore (record)
open TypedSetCopy (fresh merge slots load Pair)
open Flow.TypedTransfer (standard standard_models Models Execution execution_iff)
open TypedArrayFamily (Visits)
open TypedCtorNewComposition (expect expect_iff)
variable {half : Bool} {fs : List Factory}

theorem all_iff : All p half fs n ↔ n = 0 ∧
    ∀ f ∈ fs, Visits (Visit p · f) (p.k.elements half) := by
  induction fs with
  | nil =>
    constructor
    · intro ok
      cases ok with | done => exact ⟨rfl,fun _ no => nomatch no⟩
    · rintro ⟨rfl,_⟩; exact .done
  | cons f fs ih =>
    constructor
    · intro ok
      cases ok with
      | next head tail =>
        obtain ⟨eq,rest⟩ := ih.mp tail
        refine ⟨eq,fun g m => ?_⟩
        cases m with
        | head => exact head
        | tail _ seen => exact rest _ seen
    · rintro ⟨eq,run⟩
      exact .next (run f (.head _)) (ih.mpr ⟨eq,fun g m => run g (.tail f m)⟩)

def Schedule (p : TypedSetSlots.Program) (half : Bool) (fs : List Factory) (n : Nat) :=
  let kinds := p.k.elements half
  Trace (expect (n = 0)) () () () ∧
  Trace (TypedArrayVisits.table setup kinds fs) () (TypedArrayVisits.expected kinds fs) () ∧
  ∀ f ∈ fs, ∀ e ∈ kinds, Seen p f e

theorem schedule_iff : Schedule p half fs n ↔ All p half fs n := by
  unfold Schedule
  dsimp only
  rw [all_iff,expect_iff,TypedArrayVisits.all_steps]
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨runs,side⟩ f m
    exact TypedArrayFamily.visits_iff.mpr fun e k => visit_iff.mp ⟨runs f m e k,side f m e k⟩
  · intro all
    have steps := fun f m e k => visit_iff.mpr (TypedArrayFamily.visits_iff.mp (all f m) e k)
    exact ⟨fun f m e k => (steps f m e k).1,fun f m e k => (steps f m e k).2⟩

def Checked (p : TypedSetSlots.Program) :=
  Trace (expect (admissible p = true)) () () () ∧
  ∀ (flags : Features) (half : Bool), Schedule p half (p.options flags) p.total

theorem checked_iff : Checked p ↔ Passed p := by
  rw [Checked,expect_iff]
  exact ⟨fun ⟨config,ok⟩ => ⟨config,fun flags half => schedule_iff.mp (ok flags half)⟩,
    fun ok => ⟨ok.config,fun flags half => schedule_iff.mpr (ok.success flags half)⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedSetSlots.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedSetSlots.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedSetSlotsComposition
