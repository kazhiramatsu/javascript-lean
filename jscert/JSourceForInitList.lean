import JSourceForInitItem

/-! Keep the effects of any already evaluated prefix. A failed initializer needs only source syntax for the unvisited tail. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global Typed.Invariant.Script.GetSteps
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st post : E .t_state} {cx : E .t_execution_ctx}
  {out : E .t_out} {i : Nat} {word : Text} {strict dot : Bool}
  {key : E .t_string} {e : E .t_expr} {l : E .t_object_loc}
  {desc : Descriptor} {x : E .t_value} {v : Objects.Value}


open Typed.Invariant.Script
open Switch (Exact direct)
variable {raised : E .t_out} {name : E .t_string} {ref : E .t_ref}
  {head : Local.Item} {rest : Local.Items} {a : T}
  {labs : E (.seq .t_label)} {guard change : E (.opt .t_expr)} {body : E .t_stat}

open Local
variable {k location : T}

variable {tail : Items} {prior : E .t_out}

structure ForInit.Failed (cfg : Input) (s : E .t_state) (cx : E .t_execution_ctx)
    (items : Items) (raised : E .t_out) : Prop where
  syntaxOK : Typed.Invariant.Source (.seq itemType) items.val
  jump : Receiver.Jump raised
  proof : Exact cfg s cx (F.stat_var_decl_1 items) raised

theorem ForInit.join (beginning : Typed.Invariant.Source itemType head.val)
    (more : Typed.Invariant.Source (.seq itemType) tail.val) (jump : Receiver.Jump raised)
    (step : Exact cfg st cx (F.stat_var_decl_item_1 head) prior)
    (resume : Exact cfg st cx (F.stat_var_decl_1_2 prior tail) raised) :
    ForInit.Failed cfg st cx (F.sym47 head tail) raised := by
  have proof := items_source beginning more
  refine ⟨proof,jump,direct (node_eq r968 (single_ok proof.clean)) (by decide)
    (i := .stat_var_decl) rfl rfl (.red_stat_var_decl_cons _ _ _ _ _ _ step.run resume.run) ?_⟩
  intro term out code rule
  cases rule with
  | red_stat_var_decl_nil =>
    have nil : (F.nil_0 : Items).val = nilV := compute_eq (xs := []) r321 rfl rfl
    have eq := (singleton (unwrap r968 code).2).trans (item_cons beginning more)
    rw [nil] at eq
    cases eq
  | red_stat_var_decl_cons _ _ _ _ h t first later =>
    obtain ⟨rfl,rfl⟩ := items_same (a := h) (b := t) (head := head) (tail := tail)
      ((singleton (unwrap r968 code).2).trans (item_cons beginning more))
      more.clean
    rw [step.unique first] at later
    exact resume.unique later

theorem ForInit.first (h : Resolution cfg st cx k strict location)
    (src : Typed.Invariant.Source .t_expr e.val) (rhs : Stops cfg st cx e raised)
    (more : Typed.Invariant.Source (.seq itemType) tail.val) :
    ForInit.Failed cfg st cx (F.sym47 (F.sym42 h.place.key (F.Some_1 e)) tail) raised := by
  have beginning : Typed.Invariant.Source itemType (F.sym42 h.place.key (F.Some_1 e)).val := by
    rw [initialized_eq h.place.name src]
    exact .pair (.text h.place.name) (.some src)
  exact ForInit.join beginning more rhs.jump (ForInit.item h src rhs)
    (ForInit.no_tail rhs.jump more.clean)

theorem ForInit.after_item (item : Declaration cfg st cx head post name)
    (failed : ForInit.Failed cfg post cx tail raised) :
    Exact cfg st cx (F.stat_var_decl_1_2 (F.out_ter_2 post name) tail) raised := by
  have completed := name_result item.final item.key
  have slot : Normal post.val name.val := .value (name_value item.key)
  have ok : (F.out_ter_2 post name).val.ok = true := completed.symm ▸
    Outcome.clean (.terminated item.final (.normal slot))
  refine Switch.rule (node_eq r969 (both_ok ok failed.syntaxOK.clean)) (by decide)
    (i := .stat_var_decl_1) rfl (.red_stat_var_decl_1 _ _ _ _ _ _ failed.proof.run) ?_ ?_
  · intro term out code byp
    exact False.elim (Sequence.cannot_skip byp (by rw [code,completed]; rfl)
      item.final slot)
  · intro term out code rule
    cases rule with
    | red_stat_var_decl_1 current _ _ remaining _ _ child =>
      obtain ⟨seen,items⟩ := pair_args (unwrap r969 code).2
      have same := (read_normal (seen.trans completed)).1
      rw [show current = post from Subtype.ext same,show remaining = tail from
        Subtype.ext items] at child
      exact failed.proof.unique child

theorem ForInit.Failed.prepend (failed : ForInit.Failed cfg post cx tail raised)
    (item : Declaration cfg st cx head post name) :
    ForInit.Failed cfg st cx (F.sym47 head tail) raised :=
  ForInit.join item.syntaxOK failed.syntaxOK failed.jump item.item (ForInit.after_item item failed)

theorem ForInit.Failed.loop (failed : ForInit.Failed cfg st cx tail raised)
    (hl : labs.val.ok = true) (hg : guard.val.ok = true)
    (hc : change.val.ok = true) (hb : body.val.ok = true) :
    Execution.Derives cfg (.stat st cx (F.stat_for_var_5 labs tail guard change body) out) ↔
      out = raised :=
  Discard.init failed.jump hl hg hc hb failed.syntaxOK.clean failed.proof

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ForInit.join
#print axioms JsProof.JSCert.Source.ForInit.first
#print axioms JsProof.JSCert.Source.ForInit.after_item
#print axioms JsProof.JSCert.Source.ForInit.Failed.prepend
#print axioms JsProof.JSCert.Source.ForInit.Failed.loop
