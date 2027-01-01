import JSiteReachRules
import JSiteReachEntry

/-!
The state bound follows one fixed root, including through older saved
replies. All premises here are proofs of open or completed derivations.
An open child needs its own explicit contract. A closed child needs none.
-/
namespace JsProof.JSCert.Typed.Reach
open Concrete Total Total.Site Inspection
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

variable {cfg : Input} {p r : Execution.Needs} {g q : Judgment} {base : Watch}

def Contract (base : Watch) (need : Execution.Needs) : Prop :=
  ∀ g, need g → NoSymbols.Ready g →
    NoSymbols.Delivered g ∧ (Entry base g → Return base g)

def Interface (base : Watch) (need : Execution.Needs) (g : Judgment) : Prop :=
  need g ∧ NoSymbols.Ready g ∧ Entry base g ∧ NoSymbols.Delivered g ∧ Return base g

theorem vacant : Contract base (fun _ => False) := fun _ impossible => impossible.elim

theorem contract (table : NoSymbols.Tables cfg) (holes : Contract base p)
    (d : Execution.Open cfg p g) (ready : NoSymbols.Ready g) :
    NoSymbols.Delivered g ∧
      (Entry base g → Return base g ∧ Inspection.Open cfg (Interface base p) g) := by
  induction d with
  | hole hit =>
    obtain ⟨ok,after⟩ := holes _ hit ready
    exact ⟨ok,fun entry => ⟨after entry,.hole (Visible.combine ready.1 ok.1) ⟨hit,ready,entry,ok,after entry⟩⟩⟩
  | @infer j xs step _ ih =>
    obtain ⟨output,checks⟩ := NoSymbols.transferRule table step ready.1 ready.2
      (fun x mem h => (ih x mem h).1)
    refine ⟨output,fun entry => ?_⟩
    have earlier : Prior base xs := by
      intro x mem
      have ok := checks x mem
      have h := ih x mem ok
      exact ⟨ok.1,h.1.1,fun start => (h.2 start).1⟩
    obtain ⟨result,next⟩ := transferRule base step ready.1 output.1 entry earlier
    exact ⟨result,.infer (Visible.combine ready.1 output.1) step
      (fun x mem => ((ih x mem (checks x mem)).2 (next x mem)).2)⟩

theorem plug (table : NoSymbols.Tables cfg) (holes : Contract base p) (more : Contract base r)
    (ready : NoSymbols.Ready g) (entry : Entry base g)
    (d : Execution.Open cfg p g)
    (supplier : ∀ x, p x → NoSymbols.Ready x → Entry base x → Execution.Open cfg r x) :
    Return base g ∧ Inspection.Open cfg (Interface base r) g := by
  obtain ⟨result,verified⟩ := (contract table holes d ready).2 entry
  exact ⟨result,verified.plug (fun x h =>
    ((contract table more (supplier x h.1 h.2.1 h.2.2.1) h.2.1).2 h.2.2.1).2)⟩

theorem steps (table : NoSymbols.Tables cfg) (holes : Contract base p)
    (ready : NoSymbols.Ready g) (entry : Entry base g)
    (d : Execution.Steps cfg p [g] []) :
    Return base g ∧ Inspection.Steps cfg (Interface base p) [g] [] := by
  rw [Inspection.schedule_iff]
  exact (contract table holes (Execution.schedule_iff.mp d) ready).2 entry

theorem post (table : NoSymbols.Tables cfg) (ready : NoSymbols.Ready g)
    (run : Execution.Derives cfg g) : Post base g := by
  have proof := contract table (vacant (base:=base)) (Execution.Open.embed run) ready
  exact ⟨ready.1,proof.1.1,fun entry => (proof.2 entry).1⟩

theorem closed (table : NoSymbols.Tables cfg) (input : Invariant.InputOK g)
    (run : Execution.Derives cfg g) :
    Inspection.Certified cfg g ∧ Return (initialState g) g := by
  have ready := NoSymbols.ofInput input
  exact ⟨(NoSymbols.execution_iff table ready).mp run,
    (post table ready run).2.2 (ofInput input)⟩

theorem every (table : NoSymbols.Tables cfg) (ready : NoSymbols.Ready g)
    (entry : Entry base g) (path : NoSymbols.Visit cfg g q) :
    Entry base q ∧ Return base q := by
  induction path with
  | root run => exact ⟨entry,(post table ready run).2.2 entry⟩
  | descend rule done mem _ ih =>
    have child := NoSymbols.childrenReady table ready rule done
    have result := NoSymbols.finished table ready (.infer rule done)
    have all := transferRule base rule ready.1 result.1 entry
      (fun x m => post table (child x m) (done x m))
    exact ih (child _ mem) (all.2 _ mem)

theorem all_nodes (table : NoSymbols.Tables cfg) (input : Invariant.InputOK g)
    (path : NoSymbols.Visit cfg g q) :
    defined q = true ∧ Entry (initialState g) q ∧ Return (initialState g) q := by
  have ready := NoSymbols.ofInput input
  exact ⟨(NoSymbols.every table ready path).2.2.1,every table ready (ofInput input) path⟩

end JsProof.JSCert.Typed.Reach
