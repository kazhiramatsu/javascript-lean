import JSiteNode
import JSiteBase

/-!
Structural parts of all five judgment inputs follow from InputOK. Combining
this theorem with a local result still requires the corresponding earlier
guards and, where recorded, preservation on already derived children.
-/
namespace JsProof.JSCert.Typed.SiteModel
open Concrete Total Invariant
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
set_option backward.match.sparseCases false
set_option Elab.async false

variable {a s : Ty} {x y st : T} {k : String} {xs : List T}

private def Simple : Ty → Prop
  | .pair .. | .seq _ | .opt _ | .reply _ | .t_out => False
  | _ => True

private theorem plain (simple : Simple a) (ok : (T.node k xs).ok = true)
    (form : Form a (.node k xs))
    (stop : xs = [] ∨ route k xs.length ≠ some (k, xs.length, "node")) :
    Rep a (.node k xs) := by
  apply rep_iff.mpr
  refine ⟨ok, form, ?_⟩
  intro t v e
  cases e with
  | operand _ _ r _ _ val =>
    rcases stop with rfl|bad
    · simp at val
    · exact False.elim (bad r)
  | _ => exact False.elim simple

private theorem primitive {x : Objects.Value} (h : Form s (.val x)) : Rep s (.val x) := by
  apply rep_iff.mpr
  refine ⟨by simp [T.ok], h, ?_⟩
  intro _ _ e
  cases e

theorem source_view (h : Source s x) : ∀ t, View s t → Rep t x := by
  induction h using Source.rec (motive_2 := fun ts xs _ => Across ts xs) with
  | noArgs => exact .empty
  | args _ _ child tail => exact .cons (child _ .same) tail
  | node _ sig route _ args => exact fun _ v => node_rep sig v route args
  | nil =>
    intro t v; cases v
    exact list_rep (xs:=[]) (by simp)
  | cons _ _ child tail =>
    intro t v; cases v
    exact cons_rep (child _ .same) (tail _ .same)
  | none => intro t v; cases v; exact option_none
  | some _ child => intro t v; cases v; exact option_some (child _ .same)
  | pair _ _ l r => intro t v; cases v; exact pair_rep (l _ .same) (r _ .same)
  | text n => intro t v; cases v; exact name_rep n
  | flag b => intro t v; cases v; apply primitive; exact ⟨b,rfl⟩
  | number n => intro t v; cases v; apply primitive; exact ⟨n,rfl⟩
  | null =>
    intro t v; cases v
    exact plain trivial (goodAtom _) (Or.inl rfl) (Or.inl rfl)
  | boolLiteral b =>
    intro t v; cases v
    refine plain trivial (by simp [flag,T.ok]) (Or.inr rfl) ?_
    exact Or.inr (by decide +kernel : route "literal_bool" 1 ≠ some ("literal_bool",1,"node"))
  | numberLiteral n =>
    intro t v; cases v
    refine plain trivial (by simp [num,T.ok]) (Or.inr rfl) ?_
    exact Or.inr (by decide +kernel : route "literal_number" 1 ≠ some ("literal_number",1,"node"))
  | emptyLabel | unary | binary =>
    intro t v; cases v
    exact plain trivial (goodAtom _) trivial (Or.inl rfl)
  | name n =>
    intro t v; cases v
    refine plain trivial (by simp [T.ok,n.clean]) trivial ?_
    exact Or.inr (by decide +kernel : route "propname_identifier" 1 ≠ some ("propname_identifier",1,"node"))
  | stringName n =>
    intro t v; cases v
    refine plain trivial (by simp [T.ok,n.clean]) trivial ?_
    exact Or.inr (by decide +kernel : route "propname_string" 1 ≠ some ("propname_string",1,"node"))
  | numberName n =>
    intro t v; cases v
    refine plain trivial (by simp [T.ok,num]) trivial ?_
    exact Or.inr (by decide +kernel : route "propname_number" 1 ≠ some ("propname_number",1,"node"))
  | forIn _ _ _ _ a b c d =>
    intro t v
    have dispatch : route "stat_for_in" 4 ≠ some ("stat_for_in",4,"node") := by decide +kernel
    cases v <;> exact plain trivial (by simp [T.ok, (a _ .same).clean, (b _ .same).clean,
      (c _ .same).clean, (d _ .same).clean]) trivial (Or.inr dispatch)
  | forInVar _ n _ _ _ a b c d =>
    intro t v
    have dispatch : route "stat_for_in_var" 5 ≠ some ("stat_for_in_var",5,"node") := by decide +kernel
    cases v <;> exact plain trivial (by simp [T.ok, n.clean, (a _ .same).clean, (b _ .same).clean,
      (c _ .same).clean, (d _ .same).clean]) trivial (Or.inr dispatch)

theorem source_rep (h : Source a x) : Rep a x := source_view h _ .same

theorem prim_rep (h : Invariant.Primitive x) : Rep .t_prim x := by
  cases h <;> apply primitive <;> exact ⟨_,rfl⟩

theorem normal_rep (h : Invariant.Normal st x) (hs : StateOK st) : Rep .t_resvalue x := by
  have ok := h.clean hs
  cases h with
  | empty => exact plain trivial ok trivial (Or.inl rfl)
  | value val =>
    obtain ⟨_,rfl⟩ := val.raw
    exact primitive trivial
  | reference ref =>
    have dispatch : route "ref" 3 ≠ some ("ref",3,"node") := by decide +kernel
    cases ref <;> exact plain trivial ok trivial (Or.inr dispatch)

theorem code_rep (h : Invariant.Code st a x) (hs : StateOK st) : Rep a x := by
  induction h using Code.rec (motive_2 := fun ts xs _ => Across ts xs) with
  | noArgs => exact .empty
  | args _ _ child tail => exact .cons child tail
  | source hx => exact source_rep hx
  | expr hx => exact source_view hx _ .expr
  | stat hx => exact source_view hx _ .stat
  | prog hx => exact source_view hx _ .prog
  | literal h => exact prim_rep h
  | answer h => exact answer_rep h hs
  | object | pre => apply primitive; exact ⟨_,rfl⟩
  | environment hit =>
    obtain ⟨n, rfl⟩ := hs.env_index hit
    apply rep_iff.mpr
    refine ⟨hs.env_clean hit, trivial, ?_⟩
    intro _ _ e
    cases e
  | context h => exact context_rep h hs
  | normal h => exact normal_rep h hs
  | result h => exact result_rep h hs
  | reply h _ => exact reply_rep h
  | out h _ => exact outcome_rep h
  | none => exact option_none
  | some _ child => exact option_some child
  | pair _ _ l r => exact pair_rep l r
  | nil => exact list_rep (xs:=[]) (by simp)
  | cons _ _ child tail => exact cons_rep child tail
  | node sig rt _ args => exact node_rep sig .same rt args

def InputRep : Judgment → Prop
  | .javascript p _ => Rep .t_prog p.val
  | .prog s c p _ => Rep .t_state s.val ∧ Rep .t_execution_ctx c.val ∧ Rep .t_ext_prog p.val
  | .stat s c p _ => Rep .t_state s.val ∧ Rep .t_execution_ctx c.val ∧ Rep .t_ext_stat p.val
  | .expr s c p _ => Rep .t_state s.val ∧ Rep .t_execution_ctx c.val ∧ Rep .t_ext_expr p.val
  | @Judgment.spec t s c p _ =>
      Rep .t_state s.val ∧ Rep .t_execution_ctx c.val ∧ Rep (.request t) p.val

theorem entry {c : T} (h : Invariant.At st c a x) :
    Rep .t_state st ∧ Rep .t_execution_ctx c ∧ Rep a x :=
  ⟨state_rep h.state, context_rep h.context h.state, code_rep h.code h.state⟩

theorem input_rep {j : Judgment} (h : InputOK j) : InputRep j := by
  cases j with
  | javascript => exact source_rep h.2
  | prog | stat | expr | spec => exact entry h

theorem input_clean {j : Judgment} (h : InputRep j) : Site.Inputs j := by
  cases j with
  | javascript => exact Rep.clean h
  | prog | stat | expr | spec => exact ⟨h.1.clean, h.2.1.clean, h.2.2.clean⟩

theorem output_clean {j : Judgment} (h : OutputRep j) : Site.Output j := by
  cases j <;> exact Rep.clean h

/-- Precisely the use of a previous-child induction hypothesis. This does
not prove that the child was entered with a valid state. -/
theorem prior {cfg : Input} {j : Judgment} (d : Typed.Derives cfg j)
    (ok : InputOK j) (ih : Typed.Derives cfg j → InputOK j → OutputOK j) :
    Site.Earlier cfg j :=
  ⟨d,fun child _ => output_clean (output_rep (ih child ok))⟩

/-- Positive and negative controls for overloading, erasure and shape. -/
theorem overloaded :
    Signature "spec_to_boolean" [] .t_conv ∧
    Signature "spec_to_boolean" [.t_value] .t_ext_expr :=
  ⟨.group27 .spec_to_boolean_0, .group27 .spec_to_boolean_1⟩

theorem polymorphic :
    Signature "Some" [.t_int] (.opt .t_int) ∧
    Signature "Some" [.t_bool] (.opt .t_bool) ∧ [Ty.t_int] ≠ [.t_bool] :=
  ⟨.group1 .Some_1, .group1 .Some_1, by simp⟩

theorem good_child : Rep .t_ext_expr (.node "spec_to_boolean" [undef]) :=
  node_rep overloaded.2 .same r864 (.cons (Rep.value .undef) .empty)

theorem bad_child :
    (T.node "spec_to_boolean" [.z 0]).ok = true ∧
    ¬ Rep .t_ext_expr (.node "spec_to_boolean" [.z 0]) := by
  refine ⟨by simp [T.ok], fun rep => ?_⟩
  have child : Rep .t_value (.z 0) :=
    rep.child (.operand (i:=0) overloaded.2 .same r864 rfl rfl rfl)
  obtain ⟨_,impossible⟩ := (show ∃ v, T.z 0 = .val v from child.form)
  contradiction

/-- A raw argument cannot be recovered by simply inverting normal. -/
theorem normal_loses_width :
    normal emptyRV = normal (result "normal") ∧
    emptyRV.args.length = 0 ∧ (result "normal").args.length = 3 :=
  ⟨rfl,rfl,rfl⟩

end JsProof.JSCert.Typed.SiteModel
