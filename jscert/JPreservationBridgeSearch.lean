import JPreservationBridgeTable

/-! Arbitrary literal selectors and arbitrary finite case lists. The
    proof covers the whole relation, including the possibility that
    the first or a later selected statement list exits abruptly. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Cases
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

open JsProof.Test262.Completions.Flow (Statement)
open JsProof.Test262.Runtime (Lexeme)
open Total.Heap
open JsProof.Test262.Completions.Flow (evaluate Listed)
open JsProof.Test262.Completions (Assertion Observation World)

open JsProof.Test262.Completions (Completion Exit Event returned)
open JsProof.Test262.Completions.Flow (driver)
open Series (Plan)
variable {cfg : Input} {st : St} {cx : Ctx}
open Posted (Jump)
open Statements (Component Grammar Law Linked)
open Switch (Exact)
open JsProof.Test262.Completions.Flow (evaluation_grows)

theorem Mark.clean (a : Mark) (hs : StateOK st.val) :
    (a.hold st hs).val.ok = true := (a.safe _).normal.clean hs

theorem no_more (h : Start cfg st cx) (m : Mark) (normal : m.mode = .ordinary) :
    Exact cfg st cx (F.stat_switch_nodefault_5_2 (m.hold st h.state) F.nil_0) (m.out st h.state) :=
  Switch.fall_end (m.regular h.state normal)

theorem remaining (h : Start cfg st cx) (xs : Rows) (m : Mark) (normal : m.mode = .ordinary) :
    Exact cfg st cx (F.stat_switch_nodefault_5_2 (m.hold st h.state) (table h xs))
      ((m.next (selected (trail xs))).out st h.state) := by
  induction xs generalizing m with
  | nil =>
    change Exact _ _ _ _ ((m.next blank).out st h.state)
    rw [Mark.right]
    exact no_more h m normal
  | cons x xs ih =>
    change Exact _ _ _ _ ((m.next (x.body.mark.next (selected (trail xs)))).out st h.state)
    rw [← Mark.assoc]
    refine Switch.fall_next (m.clean h.state) x.key.source.clean (x.body.clean h)
      (table_clean h xs) (x.body.exact h) ?_
    by_cases normalBody : x.body.mark.mode = .ordinary
    · have next := ih (m.next x.body.mark) (((m.step x.body.mark normal).1).trans normalBody)
      exact Switch.fall_normal (m.clean h.state) (x.body.mark.regular h.state normalBody)
        (table_clean h xs) (m.updated x.body.mark normal) next
    · have stop : (m.next x.body.mark).mode ≠ .ordinary :=
        fun eq => normalBody (((m.step x.body.mark normal).1).symm.trans eq)
      rw [(m.next x.body.mark).skip _ stop]
      apply Switch.fall_jump (m.safe _) (x.body.mark.jump h.state normalBody) (table_clean h xs)
      exact congrArg (done st.val) (m.filled x.body.mark normal)

theorem at_match (h : Start cfg st cx) (xs : Rows) (m : Mark) :
    Exact cfg st cx (F.stat_switch_nodefault_4_2 (m.out st h.state) (table h xs))
      ((m.next (selected (trail xs))).out st h.state) := by
  by_cases normal : m.mode = .ordinary
  · exact Switch.first_normal (m.regular h.state normal) (table_clean h xs)
      (remaining h xs m normal)
  · rw [m.skip _ normal]
    exact Switch.first_jump (m.jump h.state normal) (table_clean h xs)

theorem searching (h : Start cfg st cx) (v : Selector) (xs : Rows) :
    Exact cfg st cx (F.stat_switch_nodefault_1_3 v.raw F.resvalue_empty_0 (table h xs))
      ((selected (trail (pick v xs))).out st h.state) := by
  have clean : F.resvalue_empty_0.val.ok = true := by
    rw [Switch.empty_val]
    exact Normal.clean (s := st.val) .empty h.state
  induction xs with
  | nil =>
    apply Switch.search_end v.clean clean
    rw [show F.resvalue_empty_0 = blank.hold st h.state from Subtype.ext Switch.empty_val]
    exact no_more h blank rfl
  | cons x xs ih =>
    have queue := table_clean h xs
    have active := x.body.clean h
    have read := x.key.fetched h
    refine Switch.search_more v.clean clean active queue read ?_
    rw [pick]
    by_cases hit : x.key.value = v.value
    · rw [ite_eq_left hit]
      exact Switch.search_test h.state v.clean read.value clean active queue (Selector.yes hit)
        (Switch.search_hit v.clean clean active queue (x.body.exact h) (at_match h xs x.body.mark))
    · rw [ite_eq_right hit]
      exact Switch.search_test h.state v.clean read.value clean active queue (Selector.no hit)
        (Switch.search_miss v.clean clean active queue ih)

def plain : Switch.Labels := ⟨Loop.plain,Loop.plain_typed⟩

theorem plain_clean : plain.val.ok = true := Loop.plain_source.clean

theorem Mark.finished (m : Mark) (h : Start cfg st cx) :
    Exact cfg st cx (F.stat_switch_2_2 (m.out st h.state) plain)
      (m.finish.out st h.state) := by
  obtain ⟨k,v,safe⟩ := m
  cases k with
  | ordinary => exact Switch.finish_normal ((Mark.mk .ordinary v safe).regular h.state rfl) plain_clean
  | stop =>
    have transfer := (Mark.mk .stop v safe).jump h.state (by decide : Mode.stop ≠ Mode.ordinary)
    have final := (Mark.mk .ordinary v safe).regular h.state rfl
    exact Switch.finish_break (m := (Mark.mk .stop v safe).hold st h.state)
      transfer final plain_clean rfl
  | more =>
    have transfer := (Mark.mk .more v safe).jump h.state (by decide : Mode.more ≠ Mode.ordinary)
    exact Switch.finish_continue (m := (Mark.mk .more v safe).hold st h.state)
      transfer plain_clean

theorem selector_runs (h : Start cfg st cx) (v : Selector) (xs : Rows) :
    Exact cfg st cx (F.stat_switch_3 plain v.code (F.switchbody_nodefault_1 (table h xs)))
      ((selected (trail (pick v xs))).finish.out st h.state) := by
  have read := v.fetched h
  have body : (F.switchbody_nodefault_1 (table h xs)).val.ok = true := by
    rw [Switch.plain_body (table_clean h xs),T.ok]
    exact single_ok (table_clean h xs)
  exact Switch.dispatch read plain_clean body
    (Switch.plain_begin h.state read.value plain_clean (table_clean h xs)
      (searching h v xs) (Mark.finished _ h))

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Cases
