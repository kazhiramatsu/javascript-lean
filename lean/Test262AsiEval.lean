import Test262AsiLoop

/-!
Sequencing, conditionals, loop entry and labelled jumps are stated
independently of the executable iteration budget. For each loop proof
the supplied body evaluator must justify every returned completion.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 180000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.Asi
open Values
open JsProof.Test262.Runtime (Token Lexeme)

def leaf : Stmt → Action
  | .empty,s => some (empty,s)
  | .expr e _,s => (Initial.expr e).eval s
  | .vars xs _,s => declare xs s
  | .jump again label _,s => some (⟨.jump again label,none⟩,s)
  | .failure msg _,s => some (⟨.failure msg,none⟩,s)
  | .assertSame actual expected _,s => same actual expected s
  | .missing x y ..,s => missing x y s
  | _,_ => none

def evaluate (rounds : Nat) : Stmt → Action
  | .sequence a b => append (evaluate rounds a) (evaluate rounds b)
  | .choose cond yes no => choose cond (evaluate rounds yes) (evaluate rounds no)
  | .loop name h body => fun s => do
    let (_,t) ← h.start.eval s
    Loop.spin ⟨name,h.test,h.next,evaluate rounds body⟩ rounds true .undef t
  | .after body cond _ =>
    Loop.spin ⟨none,some cond,none,evaluate rounds body⟩ rounds false .undef
  | p => leaf p

inductive Runs : Stmt → Scope → Completion → Scope → Prop where
  | simple : leaf p s = some (c,t) → Runs p s c t
  | abrupt : Runs a s c t → c.exit ≠ .normal → Runs (.sequence a b) s c t
  | sequence : Runs a s c t → c.exit = .normal → Runs b t d u →
      Runs (.sequence a b) s (d.fill c.value) u
  | choose {cond : Expr} : Expr.eval cond s = some (v,t) →
      Runs (if v.truth then yes else no) t c u →
      Runs (.choose cond yes no) s (c.fill (some .undef)) u
  | loop {h : Header} {s a t} {fn : Action} {name body c u} :
      h.start.eval s = some (a,t) →
      (∀ i r j, fn i = some (r,j) → Runs body i r j) →
      Loops ⟨name,h.test,h.next,fn⟩ true .undef t c u →
      Runs (.loop name h body) s c u
  | after {fn : Action} {body cond stop s c u} :
      (∀ i r j, fn i = some (r,j) → Runs body i r j) →
      Loops ⟨none,some cond,none,fn⟩ false .undef s c u →
      Runs (.after body cond stop) s c u

theorem sound {rounds p s c t} (ok : evaluate rounds p s = some (c,t)) : Runs p s c t := by
  induction p generalizing s c t with
  | sequence a b left right =>
    change append (evaluate rounds a) (evaluate rounds b) s = some (c,t) at ok
    unfold append at ok
    obtain ⟨⟨d,u⟩,head,tail⟩ := Objects.Assign.bind_some_iff.mp ok
    dsimp only at tail
    split at tail
    · next stop =>
      cases tail
      exact .abrupt (left head) stop
    · next normalExit =>
      obtain ⟨⟨last,v⟩,lastRun,done⟩ := Objects.Assign.bind_some_iff.mp tail
      cases done
      exact .sequence (left head) (Decidable.byContradiction normalExit) (right lastRun)
  | choose cond yes no left right =>
    change choose cond (evaluate rounds yes) (evaluate rounds no) s = some (c,t) at ok
    unfold choose at ok
    obtain ⟨⟨v,u⟩,tested,next⟩ := Objects.Assign.bind_some_iff.mp ok
    obtain ⟨⟨result,last⟩,ran,done⟩ := Objects.Assign.bind_some_iff.mp next
    cases done
    refine .choose tested ?_
    split at ran
    · next good => rw [ite_eq_left good]; exact left ran
    · next bad => rw [ite_eq_right bad]; exact right ran
  | loop name h body ih =>
    change (do let (_,u) ← h.start.eval s
               Loop.spin ⟨name,h.test,h.next,evaluate rounds body⟩ rounds true .undef u) = some (c,t) at ok
    obtain ⟨⟨a,u⟩,start,ran⟩ := Objects.Assign.bind_some_iff.mp ok
    exact .loop start (fun _ _ _ => ih) (loop_sound ran)
  | after body cond term ih => exact .after (fun _ _ _ => ih) (loop_sound ok)
  | _ => exact .simple ok

end JsProof.Test262.Asi
