import JPreservationNumericForStep

/-!
A matching transfer with an empty payload preserves the most recent
completion. A continue performs the increment and final guard, whereas
a break never performs the second write.
-/
namespace JsProof.JSCert.Typed.Invariant.Numeric
open Concrete Total Total.Heap Window Control Values
open Script.Global (Expression quiet quiet_normal)
open Local (Response Query)
open JsProof.JSCert.Source
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
  {s t l v w a b c : T} {x y z : Number}

open Local (Evaluation Target Write)
open Catch (quad four_ok)
variable {start mid post : St} {k : Opcode}

open Local (Cell Resolution reference)
variable {key : E .t_string} {addr : T} {strict free : Bool}
  {holdsAt : St → T → Prop} {frame : St → St → Prop}

open Switch (Exact Saved Report Regular Labels)
variable {labs : Labels} {stmt : Stmt} {slot : Saved} {name : Name key.val} {prior : Out}

def transfer (again : Bool) := if again then result "continue" else result "break"

def completed (st : St) (slot : Saved) : Out := F.out_ter_2 st slot

theorem report_done (hs : StateOK st.val) (hsaved : Normal st.val slot.val) :
    Regular st (completed st slot) slot := ⟨hs,.normal hsaved,emit_normal hs hsaved⟩

theorem saved_first (hs : StateOK st.val) (hsaved : Normal st.val slot.val) :
    slot.val = Loop.update F.resvalue_empty_0.val (result "normal" slot.val) := by
  rw [Switch.empty_val]
  change slot.val = if asVal slot.val == emptyRV then emptyRV else asVal slot.val
  rw [Shape.normal_stable hsaved hs]
  split
  · next h => exact (T.beq_iff _ _).mp h
  · rfl

def finalNat (again : Bool) := if again then 2 else 1

theorem Access.last_round (h : Access cfg cx key strict addr holdsAt frame)
    (bridge : Projects (Execution.Derives cfg)) (hl : labs.val.ok = true)
    (targets : labs.val.args.contains emptyLab = true)
    (first : Normal st.val slot.val)
    (seen : holdsAt st (num (.ofNat 1))) (again : Bool)
    (body : Effect cfg st.val cx.val stmt.val mid.val (transfer again))
    (after : holdsAt mid (num (.ofNat 1))) :
    ∃ last : St, (if again then frame mid last else last = mid) ∧
      holdsAt last (num (.ofNat (finalNat again))) ∧ Later mid.val last.val ∧
      Regular last (completed last slot) slot ∧
      Exact cfg st cx (roundCode labs slot name 2 stmt) (completed last slot) := by
  have read := h.guard bridge (bound := 2) (n := 1) seen (by decide)
  have saved := first.later body.frame
  cases again with
  | false =>
    have done := report_done (slot := slot) body.final saved
    refine ⟨mid,rfl,after,.refl _,done,take_break hl read body done ?_⟩
    exact targets
  | true =>
    obtain ⟨last,track,count,step⟩ := h.next (n := 1) bridge after (by decide)
    have next := h.guard bridge (bound := 2) (n := 2) count (by decide)
    have done := report_done (slot := slot) step.final (saved.later step.frame)
    refine ⟨last,track,count,step.frame,done,?_⟩
    have clean := first.clean body.state
    apply take_step hl clean clean read body rfl (.inr targets) step
    exact ForLoop.off (test := condition name 2) hl
      (ForLoop.some_clean (e := stepper name) (increment_source name).clean)
      body.source.clean next done

end JsProof.JSCert.Typed.Invariant.Numeric
