import JPreservationLoopAlways

/-!
Program inversion for JsPrettyRules.v 64–112. A statement may only be
visited after reducing the preceding elements. Keep the initial store
and the store passed to each child separate throughout the projection.
-/
namespace JsProof.JSCert.Typed.Invariant.Script
open Concrete Total Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

abbrev Prog := E .t_prog
abbrev ExtProg := E .t_ext_prog
abbrev Elements := E (.seq .t_element)
abbrev Bit := E .t_bool

structure AbruptAt (x : ExtProg) (o : Out) : Prop where
  extracted : F.out_of_ext_prog_1 x = F.Some_1 o
  abrupt : holds (F.abort_1 o)
  allowed : ¬holds (F.abort_intercepted_prog_1 x)

inductive Stage where
  | start | elements | element | finish | other

def stage : String → Stage
  | "javascript_1" => .start
  | "prog_intro" => .elements
  | "prog_1" => .element
  | "prog_2" => .finish
  | _ => .other

inductive Phase (cfg : Input) (s : St) (cx : Ctx) : Stage → ExtProg → Out → Prop where
  | resume (t : St) (p : Prog) (o : Out) :
      Execution.Derives cfg (.prog t cx p o) →
      Phase cfg s cx .start (F.javascript_1_2 (F.out_void_1 t) p) o
  | nil (b : Bit) :
      Phase cfg s cx .elements (F.prog_intro_2 b F.nil_0) (F.out_ter_2 s F.resvalue_empty_0)
  | append (b : Bit) (last : E .t_element) (front : Elements) (prior o : Out) :
      Execution.Derives cfg (.prog s cx (F.prog_intro_2 b front) prior) →
      Execution.Derives cfg (.prog s cx (F.prog_1_2 prior last) o) →
      Phase cfg s cx .elements (F.prog_intro_2 b (F.sym38 front last)) o
  | decl (t : St) (v : E .t_resvalue) (name : E .t_string)
      (params : E (.seq .t_string)) (body : E .t_funcbody) :
      Phase cfg s cx .element (F.prog_1_2 (F.out_ter_2 t v)
        (F.element_func_decl_3 name params body)) (F.out_ter_2 t v)
  | statement (t : St) (p : Stmt) (v : E .t_resvalue) (mid o : Out) :
      Execution.Derives cfg (.stat t cx p mid) →
      Execution.Derives cfg (.prog t cx (F.prog_2_2 v mid) o) →
      Phase cfg s cx .element (F.prog_1_2 (F.out_ter_2 t v) (F.element_stat_1 p)) o
  | finish (t : St) (r post : E .t_res) (v : E .t_resvalue) :
      post = F.res_overwrite_value_if_empty_2 v r →
      Phase cfg s cx .finish (F.prog_2_2 v (F.out_ter_2 t r)) (F.out_ter_2 t post)

variable {cfg : Input} {st : St} {cx : Ctx} {x : ExtProg} {o : Out} {k : String} {args : List T}

private theorem pick {b : String} {xs : List T}
    (code : x.val = .node k args) (raw : x.val = op {} b xs)
    (route : route b xs.length = some (b,xs.length,"node")) (kind : Phase cfg st cx (stage b) x o) :
    AbruptAt x o ∨ Phase cfg st cx (stage k) x o := by
  have same := (unwrap route (raw.symm.trans code)).1
  exact .inr (same ▸ kind)

theorem view (d : Execution.Derives cfg (.prog st cx x o)) (code : x.val = .node k args) :
    AbruptAt x o ∨ Phase cfg st cx (stage k) x o := by
  cases d with
  | @infer _ xs step children =>
    have first : Execution.Family00 cfg (.prog st cx x o) xs := by
      cases step <;> first | assumption | (rename_i h; cases h)
    cases first with
    | red_prog_abort _ _ _ _ g h n => exact .inl ⟨g,h,n⟩
    | red_javascript_intro_1 _ t _ p _ =>
      exact pick (xs := [(F.out_void_1 t).val,p.val]) code rfl r302
        (.resume t p o (children _ (.head _)))
    | red_prog_nil _ _ b =>
      exact pick (xs := [b.val,(F.nil_0 (a := .t_element)).val]) code rfl r445 (.nil b)
    | red_prog_cons _ _ b l f a _ =>
      exact pick (xs := [b.val,(F.sym38 f l).val]) code rfl r445
        (.append b l f a o (children _ (.head _)) (children _ (.tail _ (.head _))))
    | red_prog_1_funcdecl _ t _ v n a b =>
      exact pick (xs := [(F.out_ter_2 t v).val,(F.element_func_decl_3 n a b).val]) code rfl r442
        (.decl t v n a b)
    | red_prog_1_stat _ t _ p v a _ =>
      exact pick (xs := [(F.out_ter_2 t v).val,(F.element_stat_1 p).val]) code rfl r442
        (.statement t p v a o (children _ (.head _)) (children _ (.tail _ (.head _))))
    | red_prog_2 _ t _ r q v same =>
      exact pick (xs := [v.val,(F.out_ter_2 t r).val]) code rfl r443 (.finish t r q v same)

theorem AbruptAt.observed (a : AbruptAt x o) :
    x.val.ok = true ∧ outAt x.val = present o.val := by
  have test : op {} "abort" [o.val] = yes := a.abrupt
  have ok := single_arg (k := "abort") (v := o.val)
    (by rw [test]; exact Primitive.clean (.boolean true))
  have guard : op {} "out_of_ext_prog" [x.val] = op {} "Some" [o.val] :=
    congrArg Subtype.val a.extracted
  rw [node_eq r70 (single_ok ok)] at guard
  have clean := node_inputs guard
  rw [compute_eq (v := outAt x.val) r376 clean rfl] at guard
  exact ⟨by simpa using clean,guard⟩

theorem AbruptAt.empty (a : AbruptAt x o) (seen : outAt x.val = absent) : False :=
  (by decide : ("None" : String) ≠ "Some") (T.node.inj (seen.symm.trans a.observed.2)).1

theorem AbruptAt.normal {t v : T} (a : AbruptAt x o)
    (seen : outAt x.val = present (normalOut t v)) (state : StateOK t) (value : Normal t v) :
    False := by
  have same := singleton (T.node.inj (a.observed.2.symm.trans seen)).2
  have h : op {} "abort" [o.val] = yes := a.abrupt
  have ok : (normalOut t v).ok = true := Outcome.clean (.terminated state (.normal value))
  rw [same,compute_eq (v := no) r74 (single_ok ok) rfl] at h
  cases h

end JsProof.JSCert.Typed.Invariant.Script
