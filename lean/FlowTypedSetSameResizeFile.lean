import FlowTypedSetSameResizePaths
import FlowTypedResizeView
import FlowTypedSetRetryFile

/-! The source fixes both the expected fallback and each resize count.
The diagnostic parameter remains explicit in the source judgment. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetSameResizeComposition
open TypedSetSameResize
open Objects.TypedArrays (Witness Element)
open Objects.Resizable (Block)
open Objects.DataViews (Bytes zeros)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open Flow.Linear (Code require)
open DataViewFlow (Trace)
open TypedCtorNewComposition (expect expect_iff)
open TypedArrayFactoryComposition (required followed)
open Values (Datum)
variable {p : TypedSetSameResize.Program} {w : Witness} {i n m : Nat} {e : Element}
  {b c : Block} {h t : Bytes} {x : Datum} {xs : Column} {le success diagnostic : Bool}
open TypedResizeComposition (openView open_iff)
open TypedSetRetryComposition (Ready ready_iff size size_iff)
open TypedSetGateComposition (Linked linked_iff)
open TypedArrayFamily (Features Visits)
variable {half : Bool}

def bounds (p : TypedSetSameResize.Program) : Code Unit Unit :=
  require (p.initial.length = p.count) <| require (p.last.count < p.count) <|
  require (p.count < p.first.count) <| require (p.first.count ≤ p.maximum) <| expect (p.maximum ≤ 10)

theorem bounds_iff : Trace (bounds p) () () () ↔ Limits p := by
  rw [bounds,required,required,required,required,expect_iff]
  exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,fun v => ⟨v.count,v.smaller,v.larger,v.room,v.max⟩⟩

def Scenario (diagnostic : Bool) (p : TypedSetSameResize.Program) (e : Element) :=
  (∀ n, n ≤ p.maximum → Trace (size (n*e.bytes)) () () ()) ∧
  (∀ id, let b := block e p.initial.length p.maximum zeros
         Trace (openView id (view e) b) () (record id e b) ()) ∧
  (∀ cap, Linked ⟨e,0,none⟩ cap) ∧ ∀ le, Trial diagnostic p e le

theorem row_iff : (Trace (bounds p) () () () ∧ Scenario diagnostic p e) ↔ Row diagnostic p e := by
  rw [bounds_iff]
  constructor
  · rintro ⟨limit,size,init,access,res⟩
    exact ⟨limit,fun n m => size_iff.mp (size n m),fun i => open_iff.mp (init i),
      fun cap => linked_iff.mp (access cap),fun le => trial_iff.mp (res le)⟩
  · intro a
    exact ⟨a.limits,fun n m => size_iff.mpr (a.sizes n m),fun i => open_iff.mpr (a.constructed i),
      fun cap => linked_iff.mpr (a.lookup cap),fun le => trial_iff.mpr (a.executions le)⟩

def Batch (diagnostic : Bool) (p : TypedSetSameResize.Program) (half : Bool) :=
  let kinds := p.family.elements half
  Trace (TypedArrayVisits.visit (fun _ => bounds p) kinds) () kinds () ∧
    ∀ e ∈ kinds, Scenario diagnostic p e

theorem batch_iff : Batch diagnostic p half ↔ Visits (Row diagnostic p) (p.family.elements half) := by
  unfold Batch
  dsimp only
  rw [TypedArrayVisits.visit_iff,and_iff_right rfl,TypedArrayFamily.visits_iff]
  exact ⟨fun ⟨run,side⟩ e m => row_iff.mp ⟨run _ m,side _ m⟩,
    fun all => ⟨fun e m => (row_iff.mpr (all e m)).1,fun e m => (row_iff.mpr (all e m)).2⟩⟩

def Checked (diagnostic : Bool) (p : TypedSetSameResize.Program) :=
  p.family = family diagnostic ∧ Ready ∧ ∀ f : Features, f.direct = [.passthrough] ∧
    ∀ half, Batch diagnostic p half

theorem checked_iff : Checked diagnostic p ↔ Passed diagnostic p := by
  rw [Checked,Passed,ready_iff]
  exact and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun _ =>
    and_congr Iff.rfl (forall_congr' fun _ => batch_iff)))

def Pass (diagnostic strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked diagnostic p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass diagnostic strict effective ↔ TypedSetSameResize.Pass diagnostic strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify diagnostic p = true) (mode : Bool) : Pass diagnostic mode (script mode src) :=
  pass_iff.mpr (TypedSetSameResize.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedSetSameResizeComposition
