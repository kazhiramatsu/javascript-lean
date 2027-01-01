import JSitePlainRules
import JSiteVisibleTree

/-!
A genuine derivation under an input condition, with no assumptions on
the post-state or on alternatives outside the derivation. Ready is a
weakening of InputOK. It asks for clean operands and excludes symbols
in values. It does not imply global preservation of allocation or shape.
-/
namespace JsProof.JSCert.Typed.NoSymbols
open Concrete Total.Site Inspection
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

variable {cfg : Input} {g q : Judgment} {p r : Needs} {xs : List Judgment}

def Delivered (g : Judgment) : Prop := Output g ∧ After g
def Contract (p : Needs) : Prop := ∀ g, p g → Ready g → Delivered g
def Interface (p : Needs) (g : Judgment) : Prop := p g ∧ Ready g ∧ Delivered g

theorem vacant : Contract (fun _ => False) := fun _ h => h.elim

theorem contract (table : Tables cfg) (holes : Contract p)
    (openRun : Execution.Open cfg p g) (entry : Ready g) :
    Delivered g ∧ Inspection.Open cfg (Interface p) g := by
  induction openRun with
  | hole hit =>
    have result := holes _ hit entry
    exact ⟨result,.hole (Visible.combine entry.1 result.1) ⟨hit,entry,result⟩⟩
  | @infer j children rule _ ih =>
    have prior : Prior children := fun x m h => (ih x m h).1
    obtain ⟨result,arrived⟩ := transferRule table rule entry.1 entry.2 prior
    exact ⟨result,.infer (Visible.combine entry.1 result.1) rule
      (fun x m => (ih x m (arrived x m)).2)⟩

theorem open_iff (table : Tables cfg) (holes : Contract p) (entry : Ready g) :
    Execution.Open cfg p g ↔ Inspection.Open cfg p g :=
  ⟨fun d => (contract table holes d entry).2.weaken (fun _ h => h.1),fun d => d.raw⟩

theorem plug (table : Tables cfg) (holes : Contract p) (more : Contract r) (entry : Ready g)
    (d : Execution.Open cfg p g) (supplier : ∀ x, p x → Ready x → Execution.Open cfg r x) :
    Inspection.Open cfg r g :=
  (contract table holes d entry).2.plug
    (fun x h => (open_iff table more h.2.1).mp (supplier x h.1 h.2.1))

theorem steps_iff (table : Tables cfg) (holes : Contract p) (entry : Ready g) :
    Execution.Steps cfg p [g] [] ↔ Inspection.Steps cfg p [g] [] := by
  rw [Execution.schedule_iff, Inspection.schedule_iff, open_iff table holes entry]

theorem execution_iff (table : Tables cfg) (entry : Ready g) :
    Execution.Derives cfg g ↔ Certified cfg g :=
  Execution.Open.close_iff.symm.trans ((open_iff table vacant entry).trans Inspection.Open.close_iff)

theorem machine_iff (table : Tables cfg) (entry : Ready g) :
    Execution.Steps cfg (fun _ => False) [g] [] ↔ Inspection.Steps cfg (fun _ => False) [g] [] :=
  steps_iff table vacant entry

theorem default_iff (input : Invariant.InputOK g) :
    Execution.Derives {} g ↔ Certified {} g :=
  execution_iff defaultTables (ofInput input)

theorem javascript_iff {p : Program} {answer : E .t_out}
    (program : Invariant.Source .t_prog p.val)
    (parser : ∀ s b x, (s,b,some x) ∈ cfg.parses → Invariant.Source .t_prog x) :
    Execution.Derives cfg (.javascript p answer) ↔ Certified cfg (.javascript p answer) :=
  execution_iff (sourceTables parser) ⟨program.clean,source program⟩

theorem finished (table : Tables cfg) (entry : Ready g) (run : Execution.Derives cfg g) :
    Delivered g :=
  (contract table vacant (Execution.Open.embed run) entry).1

theorem childrenReady (table : Tables cfg) (entry : Ready g)
    (step : Execution.Applies cfg g xs) (done : ∀ x ∈ xs, Execution.Derives cfg x) :
    Remainder xs :=
  (transferRule table step entry.1 entry.2 (fun x m h => finished table h (done x m))).2

/-- At every visited node in a fixed complete derivation, independently
of which derivation was chosen. This also excludes a bad alternative with
the same root and the same answer as a successfully checked derivation. -/
inductive Visit (cfg : Input) : Judgment → Judgment → Prop where
  | root {g : Judgment} : Execution.Derives cfg g → Visit cfg g g
  | descend {g x q : Judgment} {xs : List Judgment} : Execution.Applies cfg g xs → (∀ x ∈ xs, Execution.Derives cfg x) →
      x ∈ xs → Visit cfg x q → Visit cfg g q

theorem every (table : Tables cfg) (entry : Ready g) (path : Visit cfg g q) :
    Ready q ∧ Delivered q ∧ defined q = true ∧ Visible.Scope q := by
  induction path with
  | root run =>
    have result := finished table entry run
    exact ⟨entry,result,Visible.combine entry.1 result.1,before_scope entry.2⟩
  | descend rule done mem _ ih => exact ih (childrenReady table entry rule done _ mem)

theorem noForeign (table : Tables cfg) (entry : Ready g) :
    ¬ Visible.Encounter cfg g q := by
  intro path
  induction path with
  | here foreign _ => exact (Visible.foreign_iff _).mp foreign (before_scope entry.2)
  | descend _ rule done mem _ ih => exact ih (childrenReady table entry rule done _ mem)

theorem noFault (table : Tables cfg) (entry : Ready g) :
    ¬ FirstFault (Execution.Applies cfg) g q := by
  intro path
  induction path with
  | here run bad =>
    have done := finished table entry ((executed _ _).mpr run)
    exact Bool.noConfusion (bad.symm.trans (Visible.combine entry.1 done.1))
  | child _ rule done mem _ ih =>
    exact ih (childrenReady table entry rule (fun x m => (executed _ _).mpr (done x m)) _ mem)

end JsProof.JSCert.Typed.NoSymbols
