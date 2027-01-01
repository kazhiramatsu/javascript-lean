import JPreservationSequence

/-!
Invert the snoc syntax in the statement judgment. The overloaded
append instruction is unambiguous because its left operand is a
typed list of statements and is clean.
-/
namespace JsProof.JSCert.Typed.Invariant.Sequence
open Concrete Total Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

abbrev Statements := E (.seq .t_stat)
variable {xs ys : List T} {p x y : T}

theorem snoc_inj (e : xs ++ [x] = ys ++ [y]) : xs = ys ∧ x = y := by
  have eq := congrArg List.reverse e
  simp only [List.reverse_append,List.reverse_singleton,List.singleton_append] at eq
  obtain ⟨last,front⟩ := List.cons.inj eq
  exact ⟨by simpa using congrArg List.reverse front,last⟩

theorem no_snoc (e : xs ++ [p] = []) : False := by
  have h := congrArg List.length e
  simp at h

theorem nil_list : (F.nil_0 (a := .t_stat)).val = ls [] :=
  compute_eq (k := "nil") (xs := []) (v := ls []) r321 rfl rfl

theorem singleton_list (ok : p.ok = true) :
    op {} "::" [p,(F.nil_0 (a := .t_stat)).val] = ls [p] := by
  rw [nil_list]
  exact compute_eq r47 (both_ok ok (Source.clean (Source.nil (a := .t_stat)))) rfl

theorem read_append {front : Statements} {last : Stmt}
    (eq : (F.sym41 front (F.sym47 last F.nil_0)).val = ls ys) :
    ∃ xs, front.val = ls xs ∧ ys = xs ++ [last.val] := by
  change op {} "++" [front.val,op {} "::" [last.val,(F.nil_0 (a := .t_stat)).val]] = _ at eq
  have ok := node_inputs eq
  have spine := Shape.list_form front.property rfl (Shape.both ok).1
  have tailOk := (Shape.both (inputs (Shape.both ok).2)).1
  have read : op {} "++" [front.val,op {} "::" [last.val,(F.nil_0 (a := .t_stat)).val]]
      = ls (front.val.args ++ [last.val]) := by
    apply compute_eq r41 ok
    rw [spine,singleton_list tailOk]
    rfl
  exact ⟨_,spine,(T.node.inj (eq.symm.trans read)).2⟩

theorem list_source (before : Source (.seq .t_stat) (ls xs)) (stmt : Source .t_stat p) :
    Source (.seq .t_stat) (ls (xs ++ [p])) := by
  induction xs with
  | nil => exact .cons stmt .nil
  | cons y ys ih =>
    cases before with
    | node impossible => cases impossible
    | cons first rest => exact .cons first (ih rest)

theorem append_code {front : Statements} {last : Stmt} (raw : front.val = ls xs)
    (before : Source (.seq .t_stat) (ls xs)) (stmt : Source .t_stat last.val) :
    (F.sym41 front (F.sym47 last F.nil_0)).val = ls (xs ++ [last.val]) := by
  change op {} "++" [front.val,op {} "::" [last.val,(F.nil_0 (a := .t_stat)).val]] = _
  rw [raw,singleton_list stmt.clean]
  have single : Source (.seq .t_stat) (ls [last.val]) := .cons stmt .nil
  exact compute_eq r41 (both_ok before.clean single.clean) rfl

theorem block_source (list : Source (.seq .t_stat) (ls xs)) : Source .t_stat (block xs) :=
  .node rfl (.group28 .stat_block_1) r904 (.args list .noArgs)

theorem block_code {code : Statements} (raw : code.val = ls xs)
    (source : Source (.seq .t_stat) (ls xs)) :
    (F.stat_block_1 code).val = block xs := by
  change op {} "stat_block" [code.val] = _
  rw [raw]
  exact node_eq r904 (single_ok source.clean)

end JsProof.JSCert.Typed.Invariant.Sequence
