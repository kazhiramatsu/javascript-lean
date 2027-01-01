import JPreservationLocalDeclInit

/-!
Declaration lists proceed left-to-right. The temporary name completion
is discarded by stat_var_decl_1 and the last command produces empty.
Every step supplies its own state. In particular repeating a name need
not be treated as a second declaration or as a duplicate error.
-/
namespace JsProof.JSCert.Typed.Invariant.Local
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t l d m k x y z v old : T} {n : Nat}

open Script.Global (Expression quiet quiet_normal)
variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
variable {free strict : Bool}

variable {post : St} {p : E .t_expr} {req : E (.request .t_value)} {r : Branch.Receipt}

open Switch (Exact direct)
variable {name : E .t_string} {before next : St}

variable {head : Item} {tail : Items}

abbrev itemType := Ty.pair .t_string (.opt .t_expr)

structure Declaration (cfg : Input) (st : St) (cx : Ctx)
    (head : Item) (post : St) (name : E .t_string) : Prop where
  state : StateOK st.val
  context : Context st.val cx.val
  syntaxOK : Source itemType head.val
  key : Name name.val
  final : StateOK post.val
  frame : Later st.val post.val
  item : Exact cfg st cx (F.stat_var_decl_item_1 head) (F.out_ter_2 post name)

theorem uninitialized (hs : StateOK st.val) (hc : Context st.val cx.val)
    (key : Name name.val) : Declaration cfg st cx (F.sym42 name F.None_0) st name :=
  ⟨hs,hc,by rw [bare_eq key]; exact .pair (.text key) .none,
    key,hs,.refl _,bare_item key⟩

theorem Resolution.initializer (h : Resolution cfg st cx k strict l)
    (rhs : Evaluation cfg st cx x next v)
    (write : Write cfg next cx (reference l k strict) v post) :
    Declaration cfg st cx (F.sym42 h.place.key (F.Some_1 rhs.expr)) post h.place.key := by
  have eq := initialized_eq (name := h.place.key) (p := rhs.expr) h.place.name rhs.source
  exact ⟨rhs.state,h.context,by rw [eq]; exact .pair (.text h.place.name) (.some rhs.source),
    h.place.name,write.final,rhs.frame.trans write.frame,h.item rhs write⟩

theorem item_list {tail : Items} (valid : tail.val.ok = true) :
    tail.val = ls tail.val.args := by
  obtain ⟨_,form⟩ := (Stored.typed tail.property).1 rfl valid
  rw [form]
  rfl

theorem item_cons (hd : Source itemType head.val) (tl : Source (.seq itemType) tail.val) :
    (F.sym47 head tail).val = ls (head.val :: tail.val.args) :=
  compute_eq r47 (both_ok hd.clean tl.clean) rfl

theorem items_source (hd : Source itemType head.val) (tl : Source (.seq itemType) tail.val) :
    Source (.seq itemType) (F.sym47 head tail).val := by
  rw [item_cons hd tl]
  exact .cons hd ((item_list tl.clean) ▸ tl)

theorem items_same {a : Item} {b : Items}
    (eq : (F.sym47 a b).val = ls (head.val :: tail.val.args)) (valid : tail.val.ok = true) :
    a = head ∧ b = tail := by
  obtain ⟨h,t,ok⟩ := cons_view (a := a.val) (tail := b.val) eq
    (q := head.val) (xs := tail.val.args) rfl
  exact ⟨Subtype.ext h,Subtype.ext ((item_list ok).trans
    ((congrArg ls t).trans (item_list valid).symm))⟩

def ending (s : St) := F.out_ter_2 s F.res_empty_0

theorem ending_eq (hs : StateOK st.val) : (ending st).val = normalOut st.val emptyRV := by
  have empty : F.res_empty_0.val = result "normal" emptyRV := compute_eq r469 rfl rfl
  change op {} _ [st.val,F.res_empty_0.val] = _
  rw [empty]
  exact emit hs (.normal .empty)

structure Declarations (cfg : Input) (st : St) (cx : Ctx) (items : Items) (post : St) : Prop where
  state : StateOK st.val
  context : Context st.val cx.val
  syntaxOK : Source (.seq itemType) items.val
  final : StateOK post.val
  frame : Later st.val post.val
  proof : Exact cfg st cx (F.stat_var_decl_1 items) (ending post)

theorem Declarations.empty (hs : StateOK st.val) (hc : Context st.val cx.val) :
    Declarations cfg st cx F.nil_0 st := by
  have nil : (F.nil_0 : Items).val = nilV := compute_eq (xs := []) r321 rfl rfl
  have src : Source (.seq itemType) (F.nil_0 : Items).val := by rw [nil]; exact .nil
  refine ⟨hs,hc,src,hs,.refl _,direct (node_eq r968 (single_ok src.clean)) (by decide)
    (i := .stat_var_decl) rfl rfl (.red_stat_var_decl_nil _ _) ?_⟩
  intro term out code rule
  cases rule with
  | red_stat_var_decl_nil => rfl
  | red_stat_var_decl_cons _ _ _ _ h t _ _ =>
    have eq := (singleton (unwrap r968 code).2).trans nil
    change op {} "::" [h.val,t.val] = nilV at eq
    rw [compute_eq (v := ls (h.val :: t.val.args)) r47 (node_inputs eq) rfl] at eq
    cases eq

theorem Declarations.after_item (item : Declaration cfg st cx head next name)
    (rest : Declarations cfg next cx tail post) :
    Exact cfg st cx (F.stat_var_decl_1_2 (F.out_ter_2 next name) tail) (ending post) := by
  have completed := name_result item.final item.key
  have slot : Normal next.val name.val := .value (name_value item.key)
  have ok : (F.out_ter_2 next name).val.ok = true := completed.symm ▸
    Outcome.clean (.terminated item.final (.normal slot))
  refine Switch.rule (node_eq r969 (both_ok ok rest.syntaxOK.clean)) (by decide)
    (i := .stat_var_decl_1) rfl (.red_stat_var_decl_1 _ _ _ _ _ _ rest.proof.run) ?_ ?_
  · intro term out code byp
    exact False.elim (Sequence.cannot_skip byp (by rw [code,completed]; rfl)
      item.final slot)
  · intro term out code rule
    cases rule with
    | red_stat_var_decl_1 current _ _ remaining _ _ child =>
      obtain ⟨seen,items⟩ := pair_args (unwrap r969 code).2
      have same := (read_normal (seen.trans completed)).1
      rw [show current = next from Subtype.ext same,show remaining = tail from
        Subtype.ext items] at child
      exact rest.proof.unique child

theorem Declarations.cons (item : Declaration cfg st cx head next name)
    (rest : Declarations cfg next cx tail post) :
    Declarations cfg st cx (F.sym47 head tail) post := by
  have proof := items_source item.syntaxOK rest.syntaxOK
  have tailProof := after_item item rest
  refine ⟨item.state,item.context,proof,rest.final,item.frame.trans rest.frame,
    direct (node_eq r968 (single_ok proof.clean)) (by decide) (i := .stat_var_decl) rfl rfl
      (.red_stat_var_decl_cons _ _ _ _ _ _ item.item.run tailProof.run) ?_⟩
  intro term out code rule
  cases rule with
  | red_stat_var_decl_nil =>
    have nil : (F.nil_0 : Items).val = nilV := compute_eq (xs := []) r321 rfl rfl
    have eq := (singleton (unwrap r968 code).2).trans (item_cons item.syntaxOK rest.syntaxOK)
    rw [nil] at eq
    cases eq
  | red_stat_var_decl_cons _ _ _ _ h t first later =>
    obtain ⟨rfl,rfl⟩ := items_same (a := h) (b := t) (head := head) (tail := tail)
      ((singleton (unwrap r968 code).2).trans (item_cons item.syntaxOK rest.syntaxOK))
      rest.syntaxOK.clean
    rw [item.item.unique first] at later
    exact tailProof.unique later

theorem Declarations.statement (h : Declarations cfg st cx tail post) :
    Effect cfg st.val cx.val (.node "stat_var_decl" [tail.val]) post.val (result "normal" emptyRV) := by
  have code : (F.stat_var_decl_1 tail).val = .node "stat_var_decl" [tail.val] :=
    node_eq r968 (single_ok h.syntaxOK.clean)
  rw [← code]
  refine effect h.state h.context ?_ h.proof h.final h.frame (.normal .empty) (ending_eq h.final)
  rw [code]
  exact .node rfl (.group30 .stat_var_decl_1) r968 (.args h.syntaxOK .noArgs)

end JsProof.JSCert.Typed.Invariant.Local
