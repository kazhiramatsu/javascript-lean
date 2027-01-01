import JPreservationSeries

/-! Recover the exact prefix derivation and the continuation from
    red_prog_cons. The caller need not know the returned value. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Series
open Concrete Total Window Control Sequence
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op


variable {cfg : Input} {st : St} {cx : Ctx} {e : ExtProg} {out : Out} {strict : Bool}
  {xs ys : List T} {p s c v t r u q : T}


theorem decompose (prefixOK : Entries xs)
    (run : Execution.Derives cfg (.prog st cx e out))
    (code : e.val = top strict (xs ++ [p])) :
    ∃ (prior : Out) (last : E .t_element),
      Execution.Derives cfg (.prog st cx (prefixOK.script strict) prior) ∧
      last.val = element p ∧
      Execution.Derives cfg (.prog st cx (F.prog_1_2 prior last) out) := by
  unfold top program at code
  rcases view run code with abrupt | phase
  · exact False.elim (abrupt.empty (by rw [code]; rfl))
  change Phase cfg st cx .elements e out at phase
  cases phase with
  | nil mode =>
    have impossible := (pair_args (unwrap r445 code).2).2
    rw [nil_code,snoc_items] at impossible
    exact False.elim (no_snoc (T.node.inj impossible.symm).2)
  | append mode last front prior _ left right =>
    obtain ⟨flagEq,itemsEq⟩ := pair_args (unwrap r445 code).2
    obtain ⟨first,final⟩ := read_snoc (front := front) (last := last) itemsEq
    have same : mode = Branch.bit strict := Subtype.ext flagEq
    have earlier : front = prefixOK.list := Subtype.ext first
    subst mode front
    exact ⟨prior,last,left,final,right⟩

theorem zero (state : StateOK st.val) (run : Execution.Derives cfg (.prog st cx e out))
    (code : e.val = top strict []) : out.val = normalOut st.val emptyRV := by
  unfold top program at code
  rcases view run code with abrupt | phase
  · exact False.elim (abrupt.empty (by rw [code]; rfl))
  change Phase cfg st cx .elements e out at phase
  cases phase with
  | nil mode =>
    change op {} "out_ter" [st.val,op {} "res_normal" [F.resvalue_empty_0.val]] = _
    rw [empty_slot]
    exact emit_normal state .empty
  | append mode last front _ _ _ _ =>
    have item : op {} "&" [front.val,last.val] = ls [] := (pair_args (unwrap r445 code).2).2
    have eval : op {} "&" [front.val,last.val] = ls (front.val.args ++ [last.val]) :=
      compute_eq r38 (node_inputs item) rfl
    exact False.elim (no_snoc (T.node.inj (eval.symm.trans item)).2)

theorem decl_ne {key params body : T}
    (h : op {} "element_func_decl" [key,params,body] = element p) : False :=
  (by decide : ("element_func_decl" : String) ≠ "element_stat") (unwrap r176 h).1

theorem across (state : StateOK t) (old : Saved t v)
    (run : Execution.Derives cfg (.prog st cx e out))
    (code : e.val = .node "prog_1" [normalOut t v,element p]) :
    ∃ (mid : Out) (after : St) (next : ExtProg), after.val = t ∧
      Runs cfg t cx.val p mid.val ∧
      Execution.Derives cfg (.prog after cx next out) ∧
      next.val = op {} "prog_2" [v,mid.val] := by
  rcases view run code with abrupt | phase
  · exact False.elim (abrupt.normal (by rw [code]; rfl) state old.normal)
  change Phase cfg st cx .element e out at phase
  cases phase with
  | decl => exact False.elim (decl_ne (pair_args (unwrap r442 code).2).2)
  | statement after stmt slot mid _ first finish =>
    obtain ⟨prior,last⟩ := pair_args (unwrap r442 code).2
    obtain ⟨same,stored⟩ := Shape.read_slot slot.property old.normal state prior
    have body := singleton (unwrap r177 last).2
    refine ⟨mid,after,_,same,Runs.adjust first same rfl body rfl,finish,?_⟩
    change op {} "prog_2" [slot.val,mid.val] = _
    rw [stored]

end JsProof.JSCert.Typed.Invariant.Script.Series
