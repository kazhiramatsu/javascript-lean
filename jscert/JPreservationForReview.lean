import JPreservationForGuard
import JPreservationLoopExample

/-!
A well-formed source statement, for (;;) break;. The reference rules
permit propagation from stat_for_5 before the label check, since
JsPrettyInterm.v 1464 exposes the pending outcome while lines
1621–1661 intercept for_6 and for_7 only. The other derivation follows
the explicit loop rules of JsPrettyRules.v 351–398.
-/
namespace JsProof.JSCert.Typed.Invariant.ForLoop.Reference
open Concrete Total Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

open Switch (Exact direct fields5 fields6)

variable {cfg : Input} {st next : St} {cx : Ctx} {o : Out}
variable {labs : Switch.Labels} {e : Branch.Expr} {p : Stmt} {m : Switch.Saved}
variable {guard change : E (.opt .t_expr)} {r : T}

attribute [local irreducible] JsProof.JSCert.Concrete.op

def labels : Switch.Labels := ⟨Loop.plain,Loop.plain_typed⟩
def emptyLabel : E .t_label := ⟨emptyLab,.nullary⟩
def body := F.stat_break_1 emptyLabel
def statement := F.stat_for_5 labels F.None_0 F.None_0 F.None_0 body
def record := F.res_break_1 emptyLabel
def jumped (s : St) := F.out_ter_2 s record
def consumed (s : St) := F.out_ter_2 s F.resvalue_empty_0
def pending (s : St) := F.stat_for_5_6 labels F.resvalue_empty_0
  F.None_0 (jumped s) F.None_0 body

theorem body_form : body.val = .node "stat_break" [emptyLab] :=
  node_eq r907 (single_ok (Source.clean .emptyLabel))

theorem body_source : Source .t_stat body.val := by
  rw [body_form]
  exact .node rfl (.group28 .stat_break_1) r907 (.args .emptyLabel .noArgs)

theorem statement_form : statement.val =
    .node "stat_for" [Loop.plain,absent,absent,absent,body.val] := by
  change op {} "stat_for" [Loop.plain,F.None_0.val,F.None_0.val,F.None_0.val,body.val] = _
  rw [no_init]
  have none := (Source.clean (.none (a := .t_expr)))
  exact node_eq r920 (Catch.five_ok Loop.plain_source.clean none none none body_source.clean)

theorem source : Source .t_stat statement.val := by
  rw [statement_form]
  exact .node rfl (.group29 .stat_for_5) r920 (.args Loop.plain_source
    (.args .none (.args .none (.args .none (.args body_source .noArgs)))))

theorem record_form : record.val = result "break" :=
  compute_eq (k := "res_break") (xs := [emptyLab]) r467 (single_ok (Source.clean .emptyLabel)) rfl

theorem complete (s : T) : Result s record.val := by
  rw [record_form]
  exact .stopped (.inl rfl) (.inl rfl)

theorem regular (hs : StateOK st.val) : Switch.Regular st (consumed st) F.resvalue_empty_0 := by
  have saved : Normal st.val F.resvalue_empty_0.val := by rw [Switch.empty_val]; exact .empty
  exact ⟨hs,.normal saved,emit_normal hs saved⟩

theorem received (hs : StateOK st.val) : Switch.Report st (jumped st) record.val :=
  ⟨hs,complete _,emit hs (complete _)⟩

theorem target (hs : StateOK st.val) :
    F.res_type_1 record = F.restype_break_0 ∧ holds (F.res_label_in_2 record labels) := by
  apply (Loop.stop_iff (x := record) (labs := labels) hs (complete _) Loop.plain_source.clean).mpr
  rw [record_form]
  rfl

theorem save (hs : StateOK st.val) : F.resvalue_empty_0 =
    choose (F.res_value_1 record ≠ F.resvalue_empty_0) (F.res_value_1 record)
      F.resvalue_empty_0 := by
  apply Subtype.ext
  rw [Loop.choose_eq (x := record) (b := F.resvalue_empty_0) ((complete _).clean hs) rfl,
    Switch.empty_val,record_form]
  rfl

theorem pending_form (hs : StateOK st.val) :
    (pending st).val = .node "stat_for_5" [labels.val,F.resvalue_empty_0.val,
      (@F.None_0 .t_expr).val,(jumped st).val,(@F.None_0 .t_expr).val,body.val] :=
  node_eq r925 (Switch.Defaults.six Loop.plain_source.clean
    ((regular hs).value.clean hs) no_init_clean (received hs).clean no_init_clean body_source.clean)

theorem pending_clean (hs : StateOK st.val) : (pending st).val.ok = true := by
  rw [pending_form hs,T.ok]
  exact Switch.Defaults.six Loop.plain_source.clean ((regular hs).value.clean hs)
    no_init_clean (received hs).clean no_init_clean body_source.clean

theorem jump_guard (hs : StateOK st.val) :
    F.out_of_ext_stat_1 (pending st) = F.Some_1 (jumped st) ∧
    holds (F.abort_1 (jumped st)) ∧ ¬holds (F.abort_intercepted_stat_1 (pending st)) := by
  have acquired := received hs
  have clean := pending_clean hs
  refine ⟨Subtype.ext ?_,?_,?_⟩
  · change op {} "out_of_ext_stat" [(pending st).val] = op {} "Some" [(jumped st).val]
    rw [compute_eq (v := outAt (pending st).val) r378 (single_ok clean) rfl,
      node_eq r70 (single_ok acquired.clean),pending_form hs]
    rfl
  · change op {} "abort" [(jumped st).val] = yes
    rw [acquired.actual]
    exact Sequence.abort_enabled hs (complete _) (by
      rw [record_form]; exact (by decide : "restype_break" ≠ "restype_normal"))
  · intro bad
    change op {} "abort_intercepted_stat" [(pending st).val] = yes at bad
    rw [compute_eq (v := flag (caught (pending st).val)) r78 (single_ok clean) rfl,
      pending_form hs] at bad
    exact (show no ≠ yes from nofun) bad

theorem climb (h : Derives cfg (.stat st cx (pending st) o)) :
    Derives cfg (.stat st cx statement o) :=
  .red_stat_for_none _ _ _ _ _ _ _ (.red_stat_for_2_none _ _ _ _ _ _ _
    (.red_stat_for_4 _ _ _ _ _ _ _ _ _ (.red_stat_break _ _ _) h))

theorem discarded (cfg : Input) (cx : Ctx) (hs : StateOK st.val) :
    Derives cfg (.stat st cx statement (jumped st)) :=
  let g := jump_guard hs
  climb (.red_stat_abort _ _ _ _ g.1 g.2.1 g.2.2)

theorem taken (cfg : Input) (cx : Ctx) (hs : StateOK st.val) :
    Derives cfg (.stat st cx statement (consumed st)) :=
  climb (.red_stat_for_5 _ _ _ _ _ _ _ _ _ _ _ (save hs)
    (.red_stat_for_6_break _ _ _ _ _ _ _ _ (target hs)))

theorem different (hs : StateOK st.val) : jumped st ≠ consumed st := by
  intro eq
  have bad := (received hs).actual.symm.trans ((congrArg Subtype.val eq).trans (regular hs).actual)
  rw [record_form,Switch.empty_val] at bad
  cases bad

theorem overlap (cfg : Input) (cx : Ctx) (hs : StateOK st.val) :
    Derives cfg (.stat st cx statement (jumped st)) ∧
    Derives cfg (.stat st cx statement (consumed st)) ∧ jumped st ≠ consumed st :=
  ⟨discarded cfg cx hs,taken cfg cx hs,different hs⟩

end JsProof.JSCert.Typed.Invariant.ForLoop.Reference
