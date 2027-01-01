import JPreservationCatchStores

/-!
A concrete regression over the original, fully linked initial heap.
Observable branch differences use the ES5 values of this and false.
All bound entries survive both outcomes.
-/
namespace JsProof.JSCert.Typed.Invariant.Catch
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false


def x : E .t_string := ⟨units [120],.utf16 _ (by simp)⟩
def initialCtx := F.execution_ctx_initial_1 F.false_0
def once := written initial 1 x.val yes
def twice := twoStores initial 1 x.val
def thrown (abrupt : Bool) := result "throw" (if abrupt then no else loc 21)
def expected (abrupt : Bool) := done twice (thrown abrupt)
def trial (abrupt : Bool) (o : Out) :=
  Judgment.stat F.state_initial_0 initialCtx (nested x abrupt) o

theorem x_valid : Name x.val :=
  ⟨[120],rfl,by simp [Values.Text.Valid],by decide⟩

theorem initial_receiver : initialCtx.val.atN 2 = loc 21 := by
  unfold initialCtx
  rw [projection (b := F.false_0) (v := false) flag_false]
  rfl

theorem distinct_branches : expected false ≠ expected true := by
  intro eq
  have value := congrArg (fun o : T => (o.atN 1).atN 1) eq
  change loc 21 = no at value
  cases value

variable {cfg : Input}

theorem trial_effect (bridge : Projects (Execution.Derives cfg)) (abrupt : Bool) :
    Effect cfg F.state_initial_0.val initialCtx.val (nested x abrupt).val twice (thrown abrupt) := by
  have h : Context F.state_initial_0.val initialCtx.val :=
    initial_typed_context (v := false) (b := F.false_0) flag_false
  have a : Allocation F.state_initial_0.val 1 := state_projection.symm ▸ allocation_start
  have e := nested_effect (s := F.state_initial_0) (c := initialCtx) (k := x)
    bridge initial_typed_state h a x_valid abrupt
  have out : remaining initialCtx.val abrupt = thrown abrupt := by
    unfold remaining thrown
    rw [initial_receiver]
  rw [out,state_projection] at e
  rw [state_projection]
  exact e

theorem trial_unique (bridge : Projects (Execution.Derives cfg)) (abrupt : Bool) :
    ∃ o : Out, Execution.Derives cfg (trial abrupt o) ∧
      Certified (trial abrupt o) initial initialCtx.val twice (thrown abrupt) ∧
      Shadowed initial (o.val.atN 0) 1 x.val ∧ o.val.atN 0 ≠ initial ∧ o.val.atN 0 ≠ once ∧
      (∀ y : Out, Execution.Derives cfg (trial abrupt y) → y = o) := by
  have effect := trial_effect bridge abrupt
  let o := terminal ⟨twice,effect.typed⟩ _ effect.final effect.result
  have iff (y : Out) : Execution.Derives cfg (trial abrupt y) ↔ y.val = expected abrupt :=
    Effect.iff_derives (s := F.state_initial_0) (c := initialCtx) (p := nested x abrupt) effect y
  have d := (iff o).mpr rfl
  have cert := effect.certify (st := F.state_initial_0) (cx := initialCtx)
    (e := nested x abrupt) (out := o) rfl rfl rfl d
  rw [state_projection] at cert
  have cells := observed allocation_start x.val
  exact ⟨o,d,cert,cells,cells.changed allocation_start,cells.advanced allocation_start,
    fun y h => Subtype.ext ((iff y).mp h)⟩

theorem wrong_exit (bridge : Projects (Execution.Derives cfg)) (abrupt : Bool) (o : Out)
    (wrong : o.val = expected (!abrupt)) : ¬Execution.Derives cfg (trial abrupt o) := by
  intro d
  have effect := trial_effect bridge abrupt
  have eq := wrong.symm.trans (effect.force (run (show Execution.Derives cfg
    (.stat F.state_initial_0 initialCtx (nested x abrupt) o) from d)))
  cases abrupt with
  | false => exact distinct_branches eq.symm
  | true => exact distinct_branches eq

end JsProof.JSCert.Typed.Invariant.Catch
