import JPreservationSwitchFall

/-!
Switch statement step 3 consumes a break when its target is in the
annotated label set. An ordinary result is returned unchanged. A
continue, including one with an empty payload, leaves the switch as
an abrupt completion for the surrounding loop to inspect.
-/
namespace JsProof.JSCert.Typed.Invariant.Switch
open Concrete Total Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : St} {cx : Ctx} {p : Ext} {o u : Out}
variable {labs : Labels} {prior : Out} {m : Saved} {r : T}

theorem break_result {x : E .t_res} {v : Saved} {l : E .t_label} {s : St}
    (h : Report st prior r) (eq : F.out_ter_2 s x = prior)
    (guard : x = F.res_intro_3 F.restype_break_0 v l) :
    r = result "break" v.val l.val ∧ s = st := by
  have same := h.read eq
  have raw := congrArg Subtype.val (guard.symm.trans same.2)
  exact ⟨(Labeled.decode_break raw (h.result.clean h.state)).1,same.1⟩

theorem finish_normal (h : Regular st prior m) (hl : labs.val.ok = true) :
    Exact cfg st cx (F.stat_switch_2_2 prior labs) prior := by
  have d := Execution.Derives.red_stat_switch_2_normal (cfg := cfg) st st cx m labs
  rw [Regular.identify h] at d
  refine received (node_eq r940 (both_ok h.clean hl)) (by decide)
    (i := .stat_switch_2) rfl ?_ h.state h.value d ?_
  · rw [h.actual]
    rfl
  intro term out code step
  cases step with
  | red_stat_switch_2_normal =>
    exact (fields2 (unwrap r940 code).2).1
  | red_stat_switch_2_break s _ _ record _ _ _ guard _ =>
    have eq := break_result h (s := s) (x := record) (fields2 (unwrap r940 code).2).1 guard
    cases eq.1

theorem finish_break (h : Transfer st prior (result "break" m.val))
    (held : Regular st o m) (hl : labs.val.ok = true) (hit : labs.val.args.contains emptyLab) :
    Exact cfg st cx (F.stat_switch_2_2 prior labs) o := by
  let blank : E .t_label := ⟨emptyLab,.nullary⟩
  have form : h.record = F.res_intro_3 F.restype_break_0 m blank :=
    Subtype.ext (Labeled.break_result (held.value.clean h.state)
      (Source.clean .emptyLabel)).symm
  have target := (Loop.target_iff (x := h.record) (labs := labs) h.state h.result hl).mpr hit
  have d := Execution.Derives.red_stat_switch_2_break (cfg := cfg)
    st st cx h.record m blank labs form target
  rw [h.identify,Regular.identify held] at d
  refine rule (node_eq r940 (both_ok h.clean hl)) (by decide)
    (i := .stat_switch_2) rfl d ?_ ?_
  · intro term out code skip
    apply False.elim
    apply Sequence.intercepted skip
    rw [code,h.actual]
    exact hit
  intro term out code step
  cases step with
  | red_stat_switch_2_normal _ s _ v _ =>
    exact False.elim (h.reject (s := s) (v := v) (fields2 (unwrap r940 code).2).1)
  | red_stat_switch_2_break s _ _ record v l _ guard _ =>
    obtain ⟨same,rfl⟩ := break_result h.toReport (s := s) (x := record)
      (fields2 (unwrap r940 code).2).1 guard
    apply Subtype.ext
    have raw := congrArg (fun p => p.atN 1) same
    change asVal m.val = asVal v.val at raw
    have clean := asVal_clean (v := v.val)
      (raw ▸ ((Shape.normal_stable held.value held.state).symm ▸ held.value.clean held.state))
    rw [Shape.normal_stable held.value held.state,Shape.value_stable v.property clean] at raw
    rw [← (Subtype.ext raw : m = v)]
    exact congrArg Subtype.val (Regular.identify held)

theorem finish_continue (h : Transfer st prior (result "continue" m.val))
    (hl : labs.val.ok = true) :
    Exact cfg st cx (F.stat_switch_2_2 prior labs) prior := by
  have ok := both_ok h.clean hl
  refine bypass h (node_eq r940 ok) (by decide) (i := .stat_switch_2)
    rfl ok rfl ?_ (by decide) ?_
  · rw [h.actual]
    rfl
  intro term out code step
  cases step with
  | red_stat_switch_2_normal _ s _ v _ =>
    exact h.reject (s := s) (v := v) (fields2 (unwrap r940 code).2).1
  | red_stat_switch_2_break s _ _ record _ _ _ guard _ =>
    have eq := break_result h.toReport (s := s) (x := record)
      (fields2 (unwrap r940 code).2).1 guard
    cases eq.1

end JsProof.JSCert.Typed.Invariant.Switch
