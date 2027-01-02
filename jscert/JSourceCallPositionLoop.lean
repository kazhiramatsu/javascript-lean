import JSourceCallPositionEvent

/-!
Within a function, commands are numbered from zero, counting writes as
well as loops. The two loop forms have identical test and update tokens.
The optional continue is after the update in syntax, and before it in
the execution of an iteration.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallPosition
open Typed CallTree CallReader
open Pipe (Package)

variable {source : String} {q child other : Code} {p : Package} {args : List Code}
  {i j a b : Nat} {k l : Token} {path alt : List Nat}

open CallOrder (atPath)
variable {cmds : List Param.Command} {c : Param.Command} {jump : Bool}

def prior : List Param.Command → Nat → Tokens
  | _, 0 | [], _ => []
  | c :: cs, n+1 => operation c ++ prior cs n

def shift (q : Code) (path : List Nat) (p : Package) (i : Nat) :=
  start q path + 8 + (prior p.cmds i).length

theorem prior_section (hit : cmds[i]? = some c) :
    ∃ tail, body cmds = prior cmds i ++ operation c ++ tail := by
  induction cmds generalizing i with
  | nil => cases hit
  | cons first rest ih =>
    cases i with
    | zero =>
      cases hit
      exact ⟨body rest,by rw [body,prior,List.nil_append]⟩
    | succ i =>
      obtain ⟨tail,eq⟩ := ih (i := i) hit
      exact ⟨tail,by rw [body,eq,prior]; simp only [List.append_assoc]⟩

theorem prior_strict (hit : cmds[i]? = some c) (lt : i < j) :
    (prior cmds i).length < (prior cmds j).length := by
  induction cmds generalizing i j with
  | nil => cases hit
  | cons cmd cmds ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        have nonempty : 0 < (operation cmd).length := by
          cases cmd with | write b | reset b => cases b <;> decide
        rw [prior,prior,List.length_append,List.length_nil]
        omega
      | succ i =>
        have small := ih (i := i) hit (Nat.lt_of_succ_lt_succ lt)
        rw [prior,prior,List.length_append,List.length_append]
        exact Nat.add_lt_add_left small _

theorem command_token (found : atPath q path = some (.call p args))
    (hit : p.cmds[i]? = some c) (kind : (operation c)[j]? = some k) :
    (written q)[shift q path p i + j]? = some k := by
  obtain ⟨suffix,tail⟩ := prior_section hit
  obtain ⟨limit,_⟩ := List.getElem?_eq_some_iff.mp kind
  let pre : Tokens := [.lp,.function,.lp,.x,.rp,.lc,.strict,.semi]
  have inside : (body p.cmds)[(prior p.cmds i).length + j]? = some k := by
    rw [tail,List.append_assoc,List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left,List.getElem?_append_left limit]
    exact kind
  unfold shift
  rw [Nat.add_assoc,Nat.add_assoc]
  apply segment_token found
  change ((pre ++ body p.cmds) ++ emitArgs (surfaceArgs args))[pre.length + ((prior p.cmds i).length + j)]? = some k
  rw [List.append_assoc,List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,List.getElem?_append_left (List.getElem?_eq_some_iff.mp inside).choose]
  exact inside

structure LoopMarked (q : Code) (n : Nat) : Prop where
  keyword : (written q)[n]? = some .loop
  test : (written q)[n+3]? = some .x
  assign : (written q)[n+5]? = some .x
  equals : (written q)[n+6]? = some .eq
  literal : (written q)[n+7]? = some .no

theorem loop_marks (found : atPath q path = some (.call p args))
    (hit : p.cmds[i]? = some (.reset jump)) : LoopMarked q (shift q path p i) := by
  cases jump <;> exact ⟨command_token (j := 0) found hit rfl,command_token (j := 3) found hit rfl,command_token (j := 5) found hit rfl,
    command_token (j := 6) found hit rfl,command_token (j := 7) found hit rfl⟩

end JsProof.JSCert.Source.CallPosition

#print axioms JsProof.JSCert.Source.CallPosition.prior_section
#print axioms JsProof.JSCert.Source.CallPosition.prior_strict
#print axioms JsProof.JSCert.Source.CallPosition.command_token
#print axioms JsProof.JSCert.Source.CallPosition.loop_marks
