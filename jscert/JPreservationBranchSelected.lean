import JPreservationBranchArms

/-!
Inversion of the actual continuation establishes which statement ran.
No hypothesis about the value or termination of either statement is
used for this inversion.
-/
namespace JsProof.JSCert.Typed.Invariant.Branch
open Concrete Total Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

inductive Selected (cfg : Input) (t c : T) : Bool → T → T → T → Prop where
  | positive {p q a} : Runs cfg t c p a → Selected cfg t c true p q a
  | negative {p q a} : Runs cfg t c q a → Selected cfg t c false p (present q) a
  | skip {p} : Selected cfg t c false p absent (normalOut t emptyRV)

variable {cfg : Input} {s c x t p q u r out : T} {b : Bool}

theorem read_receipt {st : St} {a : Bool} (eq : (receipt st a).val = answer t (flag b)) :
    st.val = t ∧ a = b := by
  change op {} "vret" [st.val,op {} "value_prim" [op {} "prim_bool" [flag a]]] = _ at eq
  rw [to_value] at eq
  obtain ⟨same,value⟩ := read_vret eq
  have test := read_bool_exact value
  refine ⟨same,?_⟩
  cases a <;> cases b <;> first | rfl | cases test

theorem observed (state : StateOK t) (valid : q.ok = true)
    (h : Runs cfg s c (decision t b p q) out) : Selected cfg t c b p q out := by
  obtain ⟨st,cx,e,o,_,ctx,code,rfl,d⟩ := h
  unfold decision at code
  rcases reveal d code (by decide) with bypass | rule
  · exact False.elim (bypass.invalid (by rw [code]; rfl))
  change Clause cfg .stat_if_1 st cx e o at rule
  cases rule with
  | red_stat_if_1_true _ after _ stmt alt _ selected =>
    change op {} "stat_if_1" [(receipt after true).val,stmt.val,alt.val] = _ at code
    obtain ⟨guard,arm,_⟩ := triple (unwrap r933 code).2
    obtain ⟨same,rfl⟩ := read_receipt guard
    exact .positive (Runs.adjust selected same ctx arm rfl)
  | red_stat_if_1_false _ after _ stmt alt _ selected =>
    change op {} "stat_if_1" [(receipt after false).val,stmt.val,op {} "Some" [alt.val]] = _ at code
    obtain ⟨guard,_,arm⟩ := triple (unwrap r933 code).2
    obtain ⟨same,rfl⟩ := read_receipt guard
    have ok : alt.val.ok = true := single_arg (k := "Some") (by rw [arm]; exact valid)
    rw [node_eq r70 (single_ok ok)] at arm
    rw [← arm]
    exact .negative (Runs.adjust selected same ctx rfl rfl)
  | red_stat_if_1_false_implicit _ after _ stmt =>
    change op {} "stat_if_1" [(receipt after false).val,stmt.val,absent] = _ at code
    obtain ⟨guard,_,arm⟩ := triple (unwrap r933 code).2
    obtain ⟨same,rfl⟩ := read_receipt guard
    change Selected cfg t c false p q
      (op {} "out_ter" [after.val,op {} "res_normal" [emptyRV]])
    rw [same,emit_normal state .empty,← arm]
    exact .skip

theorem Test.selected (test : Test cfg s c x t b) (valid : q.ok = true)
    (h : Runs cfg s c (branch x p q) out) : Selected cfg t c b p q out := by
  obtain ⟨st,cx,e,o,entry,ctx,code,rfl,d⟩ := h
  unfold branch at code
  rcases reveal d code (by decide) with bypass | rule
  · exact False.elim (bypass.invalid (by rw [code]; rfl))
  change Clause cfg .stat_if st cx e o at rule
  cases rule with
  | red_stat_if _ _ guard stmt alt reply _ converted selected =>
    change op {} "stat_if" [guard.val,stmt.val,alt.val] = _ at code
    obtain ⟨expr,left,right⟩ := triple (unwrap r932 code).2
    have delivered := (test.characterize entry ctx expr).mp converted
    have clean := node_inputs code
    rw [expr,left,right] at clean
    have taken : (F.stat_if_1_3 reply stmt alt).val = decision t b p q := by
      change op {} "stat_if_1" [reply.val,stmt.val,alt.val] = _
      rw [delivered,left,right]
      exact node_eq r933 (three_ok (answer_flag test.final b)
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp clean).2).1 valid)
    exact observed test.final valid (Runs.adjust selected entry ctx taken rfl)

theorem Selected.otherwise {a} (h : Selected cfg t c false q out a)
    (some : out = present p) : Runs cfg t c p a := by
  cases h with
  | negative run => exact (singleton (T.node.inj some).2) ▸ run
  | skip => exact False.elim (none_ne_some some)

theorem Selected.missing (h : Selected cfg t c false p q out) (none : q = absent) :
    out = normalOut t emptyRV := by
  cases h with
  | negative => exact False.elim ((by decide : ("Some" : String) ≠ "None") (T.node.inj none).1)
  | skip => rfl

theorem Arms.force (a : Arms cfg t c b p q u r) (selected : Selected cfg t c b p q out) :
    out = done u r := by
  cases a with
  | positive eff _ _ => cases selected with | positive run => exact eff.force run
  | negative _ _ eff => exact eff.force (selected.otherwise rfl)
  | skip => exact selected.missing rfl

theorem branch_forced (test : Test cfg s c x t b) (arms : Arms cfg t c b p q u r) :
    Forces cfg s c (branch x p q) (done u r) :=
  fun run => arms.force (test.selected arms.source.2.clean run)

end JsProof.JSCert.Typed.Invariant.Branch
