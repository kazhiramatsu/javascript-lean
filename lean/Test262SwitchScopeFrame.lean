import Test262SwitchScopeBlock

/-!
Each lexical switch allocates one address, whether or not the declaration executes. The address is fresh on entry. No later switch can initialize a slot belonging to a skipped case, and closures held by an earlier switch retain their binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SwitchScope
open GeneratorMeta (unpack)

def Fresh (s : Store) : Prop := ∀ i, s.next ≤ i → lookup i s.slots = none

structure Frame (n : Nat) (s t : Store) : Prop where
  next : t.next = s.next
  prior : ∀ i, i ≠ n → lookup i t.slots = lookup i s.slots

theorem Frame.refl (n : Nat) (s : Store) : Frame n s s :=
  ⟨rfl,fun _ _ => rfl⟩

theorem Frame.trans {n a b c} (p : Frame n a b) (q : Frame n b c) : Frame n a c :=
  ⟨q.next.trans p.next,fun i h => (q.prior i h).trans (p.prior i h)⟩

theorem Expr.frame {site expr s value t}
    (hit : Expr.eval site expr s = some (value,t)) :
    t.next = s.next ∧ t.slots = s.slots := by
  cases expr with
  | literal => cases hit;exact ⟨rfl,rfl⟩
  | save source name last =>
    obtain ⟨u,ev,eq⟩ := unpack hit
    cases eq
    cases source with
    | none => cases ev;exact ⟨rfl,rfl⟩
    | some =>
      obtain ⟨_,_,rfl⟩ := performed ev
      exact ⟨rfl,rfl⟩

theorem selector_frame {site x a s out} (hit : selector site x a s = some out) (n : Nat) :
    Frame n s out.2 := by
  obtain ⟨⟨v,t⟩,ev,eq⟩ := unpack hit
  cases eq
  obtain ⟨same,slots⟩ := Expr.frame ev
  exact ⟨same,fun i _ => congrArg (lookup i) slots⟩

theorem selected_frame {site x cs fb s out}
    (hit : CaseBlock.Selected (selector site x) (B := List Stmt) cs fb s out) (n : Nat) :
    Frame n s out.2 := by
  induction hit with
  | exhausted => exact .refl _ _
  | defer _ ih => exact ih
  | thrown h | matched h => exact selector_frame h n
  | miss h _ ih => exact (selector_frame h n).trans ih

def active (n : Nat) : Site → Prop
  | .lexical i => i = n
  | _ => True

theorem stmt_frame {site a s v t n} (allowed : active n site)
    (hit : Stmt.eval site a s = some (v,t)) : Frame n s t := by
  cases a with
  | save | varF => cases hit;exact ⟨rfl,fun _ _ => rfl⟩
  | varX =>
    cases site <;> cases hit
    exact ⟨rfl,fun _ _ => rfl⟩
  | letX x =>
    cases site with
    | lexical i =>
      change i = n at allowed
      subst i
      obtain ⟨_,_,eq⟩ := unpack hit
      cases eq
      refine ⟨rfl,?_⟩
      intro j ne
      change lookup j ((n,x)::s.slots) = _
      rw [lookup,ite_eq_right ne]
    | _ => cases hit

theorem sequence_frame {site as v s out n} (allowed : active n site)
    (hit : sequence site as v s = some out) : Frame n s out.2 := by
  induction as generalizing s v with
  | nil => cases hit;exact .refl _ _
  | cons a xs ih =>
    obtain ⟨⟨u,t⟩,first,rest⟩ := unpack hit
    exact (stmt_frame allowed first).trans (ih rest)

theorem fall_frame {site cs v s out n} (allowed : active n site)
    (hit : CaseBlock.Falls (A := Expr) (body site) cs v s out) : Frame n s out.2 := by
  induction hit with
  | complete => exact .refl _ _
  | forward h _ ih => exact (sequence_frame allowed h).trans ih
  | abrupt h _ =>
    have same := sequence_frame allowed h
    exact same

theorem case_frame {site cs x s out n} (allowed : active n site)
    (hit : CaseBlock.Execution .undef (selector site x) (body site) cs s out) :
    Frame n s out.2 := by
  cases hit with
  | failed h => exact selected_frame h n
  | start h tail => exact (selected_frame h n).trans (fall_frame allowed tail)

theorem Executed.lexical {expr cs s out} (hit : Executed ⟨true,expr,cs⟩ s out) :
    out.2.next = s.next+1 ∧
    ∀ i, i ≠ s.next → lookup i out.2.slots = lookup i s.slots := by
  obtain ⟨x,t,site,u,first,openEq,rest⟩ := hit
  obtain ⟨next,slots⟩ := Expr.frame first
  change (Site.lexical t.next,{t with next := t.next+1}) = (site,u) at openEq
  cases openEq
  have kept := case_frame (n := t.next) (site := .lexical t.next) rfl rest
  refine ⟨kept.next.trans (congrArg Nat.succ next),?_⟩
  intro i ne
  exact (kept.prior i (fun h => ne (h.trans next))).trans (congrArg (lookup i) slots)

theorem Executed.nonlexical {expr cs s out} (hit : Executed ⟨false,expr,cs⟩ s out) :
    out.2.next = s.next ∧ ∀ i, lookup i out.2.slots = lookup i s.slots := by
  obtain ⟨x,t,site,u,first,openEq,rest⟩ := hit
  obtain ⟨next,slots⟩ := Expr.frame first
  change (Site.block,t) = (site,u) at openEq
  cases openEq
  have kept (n : Nat) := case_frame (n := n) (site := .block) trivial rest
  exact ⟨(kept 0).next.trans next,fun i =>
    ((kept (i+1)).prior i (Nat.ne_of_lt (Nat.lt_succ_self _))).trans (congrArg (lookup i) slots)⟩

theorem Executed.fresh {b s out} (hit : Executed b s out) (valid : Fresh s) : Fresh out.2 := by
  obtain ⟨lex,expr,cs⟩ := b
  intro i bound
  cases lex with
  | false =>
    obtain ⟨next,unchanged⟩ := hit.nonlexical
    exact (unchanged _).trans (valid _ (next ▸ bound))
  | true =>
    obtain ⟨next,prior⟩ := hit.lexical
    rw [next] at bound
    exact (prior _ (Nat.ne_of_gt bound)).trans (valid _ (Nat.le_of_lt bound))

end JsProof.Test262.SwitchScope
