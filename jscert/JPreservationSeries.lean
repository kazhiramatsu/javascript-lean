import JPreservationProgramFinish

/-!
Top-level statement lists and the matching program trees of ES5 §14.
Source order is preserved across the distinct list encodings used by
stat_block and prog_intro. Declarations are not statement elements.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Series
open Concrete Total Window Control Sequence
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op


def items (xs : List T) := xs.map element
def top (strict : Bool) (xs : List T) := program (flag strict) (items xs)

structure Entries (xs : List T) : Prop where
  source : Source (.seq .t_element) (ls (items xs))
  typed : Has (.seq .t_element) (ls (items xs))

variable {cfg : Input} {st : St} {cx : Ctx} {e : ExtProg} {out : Out} {strict : Bool}
  {xs ys : List T} {p s c v t r u q : T}


theorem snoc_items : items (xs ++ [p]) = items xs ++ [element p] := by
  simp [items]

theorem Entries.nil : Entries [] := by
  refine ⟨.nil,?_⟩
  change Has (.seq .t_element) nilV
  exact nil_code ▸ (@F.nil_0 .t_element).property

def Entries.list (h : Entries xs) : Elements := ⟨_,h.typed⟩

def Entries.script (h : Entries xs) (strict : Bool) : Prog :=
  F.prog_intro_2 (Branch.bit strict) h.list

theorem Entries.spelling (h : Entries xs) (strict : Bool) :
    (h.script strict).val = top strict xs :=
  node_eq r445 (both_ok (Branch.boolean_clean strict) h.source.clean)

theorem Entries.syntax (h : Entries xs) (strict : Bool) : Source .t_prog (top strict xs) :=
  .node rfl (.group15 .prog_intro_2) r445 (.args (.flag strict) (.args h.source .noArgs))

theorem append_item (list : Source (.seq .t_element) (ls ys)) (last : Source .t_element p) :
    Source (.seq .t_element) (ls (ys ++ [p])) := by
  induction ys with
  | nil => exact .cons last .nil
  | cons x rest ih =>
    cases list with
    | node bad => cases bad
    | cons first next => exact .cons first (ih next)

theorem singleton_item {stmt : Stmt} (source : Source .t_stat stmt.val) :
    (F.element_stat_1 stmt).val = element stmt.val :=
  node_eq r177 (single_ok source.clean)

theorem append_code {stmt : Stmt} (front : Entries xs) (source : Source .t_stat stmt.val) :
    (F.sym38 front.list (F.element_stat_1 stmt)).val = ls (items (xs ++ [stmt.val])) := by
  change op {} "&" [ls (items xs),(F.element_stat_1 stmt).val] = _
  rw [singleton_item source,snoc_items]
  exact compute_eq r38 (both_ok front.source.clean (elem_source source).clean) rfl

theorem Entries.push (h : Entries xs) (source : Source .t_stat p) (typed : Has .t_stat p) :
    Entries (xs ++ [p]) := by
  let stmt : Stmt := ⟨p,typed⟩
  constructor
  · rw [snoc_items]
    exact append_item h.source (elem_source source)
  · exact append_code (stmt := stmt) h source ▸ (F.sym38 h.list (F.element_stat_1 stmt)).property

theorem read_snoc {front : Elements} {last : E .t_element}
    (h : (F.sym38 front last).val = ls (items (xs ++ [p]))) :
    front.val = ls (items xs) ∧ last.val = element p := by
  change op {} "&" [front.val,last.val] = _ at h
  have ok := node_inputs h
  have form := Shape.list_form front.property rfl (Shape.both ok).1
  have eval : op {} "&" [front.val,last.val] = ls (front.val.args ++ [last.val]) :=
    compute_eq r38 ok rfl
  rw [snoc_items] at h
  obtain ⟨start,final⟩ := snoc_inj (T.node.inj (eval.symm.trans h)).2
  rw [start] at form
  exact ⟨form,final⟩

end JsProof.JSCert.Typed.Invariant.Script.Series
