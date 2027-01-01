import JPreservationNumericForRounds

/-!
The second body receives the actual post-increment state. Its own
effect is independent of the frame used for writing the counter, and
the last state and counter are observable in the conclusion.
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

theorem Access.rounds {kept : St → St → Prop}
    (h : Access cfg cx key strict addr holdsAt frame)
    (bridge : Projects (Execution.Derives cfg))
    (hl : Source (.seq .t_label) labs.val) (targets : labs.val.args.contains emptyLab = true)
    (old : holdsAt st v) (again : Bool)
    (first : ∀ {s}, frame st s → holdsAt s (num (.ofNat 0)) →
      Normal s.val slot.val ∧ Effect cfg s.val cx.val stmt.val s.val (result "normal" slot.val))
    (second : ∀ {s}, frame st s → holdsAt s (num (.ofNat 1)) →
      ∃ t : St, kept s t ∧ holdsAt t (num (.ofNat 1)) ∧
        Effect cfg s.val cx.val stmt.val t.val (transfer again)) :
    ∃ middle changed last : St, frame st middle ∧ kept middle changed ∧
      (if again then frame changed last else last = changed) ∧
      holdsAt last (num (.ofNat (finalNat again))) ∧
      Effect cfg st.val cx.val (Numeric.rounds key.val labs.val stmt.val)
        last.val (result "normal" slot.val) := by
  obtain ⟨start,init,f0,zero⟩ := h.install bridge old (.ofNat 0)
  have named := (h.resolve old).place.name
  have read := h.guard bridge (bound := 2) (n := 0) zero (by decide)
  obtain ⟨keep,body⟩ := first f0 zero
  obtain ⟨middle,f1,one,inc⟩ := h.next bridge (n := 0) zero (by decide)
  obtain ⟨changed,kept,after,bail⟩ := second (h.trans f0 f1) one
  obtain ⟨last,track,count,adv,done,round⟩ :=
    h.last_round (name := named) bridge hl.clean targets (keep.later inc.frame) one again bail after
  have blank : F.resvalue_empty_0.val.ok = true := by rw [Switch.empty_val]; exact Normal.empty.clean init.state
  have step := take_step hl.clean blank (keep.clean body.state) read body
    (saved_first body.state keep) (.inl rfl) inc round
  have code := initial_head hl.clean body.source.clean init step
  have raw := loopCode_eq hl.clean body.source named
  have finish := (init.frame.trans inc.frame).trans (bail.frame.trans adv)
  refine ⟨middle,changed,last,h.trans f0 f1,kept,track,count,?_⟩
  rw [←raw]
  exact Local.effect init.state init.context (raw.symm ▸ rounds_source hl body.source named)
    code done.state finish done.result done.actual

end JsProof.JSCert.Typed.Invariant.Numeric
