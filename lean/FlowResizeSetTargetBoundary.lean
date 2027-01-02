import FlowResizeSetTargetChecked

/-! The old Steps witness does not relate adjacent abstract rows.
It still keeps the target bytes. The synchronized execution removes
that freedom after both an assertion and a caught exception. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSetTarget
open Flow.Linear (Code machine)
open Flow (Runs)
open DataViewFlow (Trace)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.DataViews (zeros)
open IteratorResize (Region extent)
open IteratorResizeEdit (cell pack unpackCells)
open IteratorRegrow (Views)
open TypedRABSetTarget (Packet Command Argument Expected full)
open TypedRABSetSource (toIndex)
open TypedResizeComposition (snapshot snapshot_iff)
variable {e : Element} {r : Region} {le : Bool} {b t : Block} {xs ys p q : Packet}
  {x : Option Nat} {arg : Argument} {exit : Expected} {table : Views}
  {op : Command} {ops : List Command}
open TypedRABSetTarget (invoke)

theorem failed_row (ok : invoke r p arg x exit = some q) (err : exit ≠ .returns) : q = p := by
  cases arg with
  | proxy =>
    rw [invoke] at ok
    by_cases h : toIndex x ≤ 10 ∧ r.length p.length = none ∧ exit = .type
    · rw [ite_eq_left h] at ok;exact (Option.some.inj ok).symm
    · rw [ite_eq_right h] at ok;cases ok
  | array xs =>
    rw [invoke,TypedRABSetTarget.copy] at ok
    by_cases h : toIndex x ≤ 10 ∧ xs.length ≤ 10 ∧ TypedRABSetTarget.admitted xs = true
    · rw [ite_eq_left h] at ok
      cases live : r.length p.length with
      | none => rw [live] at ok;cases ok
      | some n =>
        rw [live] at ok
        dsimp only at ok
        by_cases room : toIndex x+xs.length ≤ n
        · rw [ite_eq_left room,ite_eq_right err] at ok;cases ok
        · rw [ite_eq_right room] at ok
          by_cases range : exit = .range
          · rw [ite_eq_left range] at ok;exact (Option.some.inj ok).symm
          · rw [ite_eq_right range] at ok;cases ok
    · rw [ite_eq_right h] at ok;cases ok

theorem failed_call {name : IteratorResize.Name}
    (ok : Checked table e le p b [.call name arg x exit] q t) (err : exit ≠ .returns) :
    q = p ∧ t = b := by
  obtain ⟨_,_,_,⟨edge,row⟩,_,rfl,rfl⟩ := ok
  exact ⟨failed_row (r:=table.get name) (arg:=arg) (x:=x) row err,
    abrupt (r:=table.get name) (arg:=arg) (x:=x) edge err⟩

def sampleKind : Element := .bigInt64
def sampleRegion : Region := ⟨0,some 1⟩
def sampleViews : Views := ⟨sampleRegion,sampleRegion,sampleRegion,sampleRegion⟩
def sampleCall : Command := .call .fixed .proxy none .type
def sampleBlock := extent sampleKind 0 zeros

theorem sampleReady : Scene sampleKind true [] sampleBlock :=
  snapshot_iff.mpr (IteratorResizeEdit.transfer
    (IteratorStable.empty_image (n:=0) sampleKind true (Nat.zero_le _)))

theorem sampleLegacy :
    TypedRABSetTarget.Act sampleViews sampleKind true [6] sampleBlock sampleCall sampleBlock ∧
    TypedRABSetTarget.Steps sampleViews sampleKind true [] sampleBlock [sampleCall,sampleCall] ∧
    ¬ Checked sampleViews sampleKind true [] sampleBlock [sampleCall] [6] sampleBlock := by
  have edge (xs : Packet) :
      TypedRABSetTarget.Act sampleViews sampleKind true xs sampleBlock sampleCall sampleBlock :=
    .call (.proxy (.beforeSet rfl TypedRABSetTarget.Trap.interrupted))
  refine ⟨edge [6],.more (edge []) (.more (edge [6]) (.done (snapshot_iff.mp sampleReady))),?_⟩
  intro bad
  cases (failed_call bad (by decide)).1

theorem sampleRetained :
    ∃ t, Checked sampleViews sampleKind true [] sampleBlock [sampleCall,sampleCall] [] t :=
  (synchronized_iff sampleReady).mpr (Flow.Linear.trace_iff.mpr rfl)

end JsProof.Test262.ResizeSetTarget
