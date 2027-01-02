import JSourceCallPositionProbe

/-!
No command contains another function definition. If two loop positions
agree, they must belong to the same invocation and the same command.
Both loop tests of that one command may share its source position.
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

open CallOrder (atPath path_injective)
variable {args' : List Code} {p' : Package} {id otherId : Nat} {c d : Param.Command}
  {s t : Loop}

theorem no_inner_function (cmds : List Param.Command) : Token.function ∉ body cmds := by
  induction cmds with
  | nil => decide
  | cons cmd cs ih =>
    have excluded : Token.function ∉ operation cmd := by
      cases cmd with | write b | reset b => cases b <;> decide
    simp only [body,List.mem_append,excluded,ih,or_self,not_false_eq_true]

theorem not_keyword (found : atPath q path = some (.call p args))
    (after : start q path + 1 < i) (inside : i < start q path + (head p.cmds).length) :
    (written q)[i]? ≠ some .function := by
  obtain ⟨tail,eq⟩ := segment found
  let z := i - start q path
  have past : 2 ≤ z := by unfold z; omega
  have bound : z < (head p.cmds).length := by unfold z; omega
  rw [eq,List.append_assoc,List.getElem?_append_right
    (show (before q path).length ≤ i from Nat.le_of_lt (Nat.lt_of_succ_lt after))]
  change (emit (surface (.call p args)) ++ tail)[z]? ≠ _
  rw [surface,emit,List.append_assoc,List.getElem?_append_left bound]
  let suffix : Tokens := [.lp,.x,.rp,.lc,.strict,.semi] ++ body p.cmds
  change ([Token.lp,.function] ++ suffix)[z]? ≠ _
  rw [List.getElem?_append_right past]
  intro hit
  have mem := List.mem_of_getElem? hit
  have clear : Token.function ∉ suffix := by
    simp [suffix,no_inner_function]
  exact clear mem

theorem command_inside (q : Code) (path : List Nat) (hit : p.cmds[i]? = some c) :
    shift q path p i < start q path + (head p.cmds).length := by
  have nonempty : 0 < (operation c).length := by
    cases c with | write x | reset x => cases x <;> decide
  obtain ⟨suffix,eq⟩ := prior_section hit
  let fixed : Tokens := [.lp,.function,.lp,.x,.rp,.lc,.strict,.semi]
  have size : (head p.cmds).length = 8 + (body p.cmds).length :=
    List.length_append (as := fixed) (bs := body p.cmds)
  rw [size,eq,List.length_append,List.length_append,shift]
  omega

theorem commands_separate (found : atPath q path = some (.call p args))
    (second : atPath q alt = some (.call p' args'))
    (hit : p.cmds[i]? = some c) (lt : start q path < start q alt) (j : Nat) :
    shift q path p i < shift q alt p' j := by
  have begins := (marks_exact second).keyword
  change (written q)[start q alt + 1]? = some .function at begins
  have endAt : start q path + (head p.cmds).length ≤ start q alt + 1 :=
    Nat.le_of_not_gt fun no => not_keyword found (Nat.succ_lt_succ lt) no begins
  have le := Nat.lt_of_lt_of_le (command_inside q path hit) endAt
  unfold shift at le ⊢
  omega

theorem shift_injective (one : atPath q path = some (.call p args))
    (two : atPath q alt = some (.call p' args'))
    (first : p.cmds[i]? = some c) (last : p'.cmds[j]? = some d)
    (eq : shift q path p i = shift q alt p' j) : path = alt ∧ i = j := by
  rcases Nat.lt_trichotomy (start q path) (start q alt) with lt|same|gt
  · exact False.elim (Nat.ne_of_lt (commands_separate one two first lt j) eq)
  · have paths := starts_injective one two same
    subst alt
    cases one.symm.trans two
    refine ⟨rfl,?_⟩
    unfold shift at eq
    rcases Nat.lt_trichotomy i j with lt|rfl|gt
    · have earlier := prior_strict first lt
      omega
    · rfl
    · have earlier := prior_strict last gt
      omega
  · exact False.elim (Nat.ne_of_lt (commands_separate two one last gt i) eq.symm)

theorem loop_unique (left : loopAt source id i = some s) (right : loopAt source otherId j = some t)
    (shared : s.keyword = t.keyword ∨ s.test = t.test ∨ s.assign = t.assign) :
    id = otherId ∧ i = j := by
  obtain ⟨doc,path,p,args,jump,ready,one,found,hit,a⟩ := loopAt_iff.mp left
  obtain ⟨other,alt,p',args',jump',ok,two,term,item,b⟩ := loopAt_iff.mp right
  cases Option.some.inj ((index_iff.mpr ready).symm.trans (index_iff.mpr ok))
  have same : shift doc.tree path p i = shift doc.tree alt p' j := by
    rcases shared with eq|eq|eq
    · exact ready.same_index a.keyword b.keyword eq
    · exact Nat.add_right_cancel (ready.same_index a.test b.test eq)
    · exact Nat.add_right_cancel (ready.same_index a.assign b.assign eq)
  obtain ⟨rfl,rfl⟩ := shift_injective found term hit item same
  exact ⟨path_injective one two,rfl⟩

end JsProof.JSCert.Source.CallPosition

#print axioms JsProof.JSCert.Source.CallPosition.no_inner_function
#print axioms JsProof.JSCert.Source.CallPosition.not_keyword
#print axioms JsProof.JSCert.Source.CallPosition.command_inside
#print axioms JsProof.JSCert.Source.CallPosition.commands_separate
#print axioms JsProof.JSCert.Source.CallPosition.shift_injective
#print axioms JsProof.JSCert.Source.CallPosition.loop_unique
