import ObjectRegExpContextExec
import ObjectArraySearchWindow

/-! Greedy c.* consumes exactly the non-terminating units after c.
The proof uses the continuation-based RepeatMatcher at every step. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpGreedyTail
open Values (Text)
open RegExpCore (initial Repeat Class Hit character character_forward)
open RegExpContext (Rule Tried)

def dot := (RegExpUnit.Atom.dot false).accept
def star : Repeat := ⟨character dot,[],true⟩

def stops : Text → Bool
  | [] => true
  | u :: _ => !dot u

theorem step (lo i c : Nat) (cs : Text) :
    star.step star.run lo none (initial i (c :: cs)) some =
    if dot c then star.run (lo-1) none (initial (i+1) cs) some else none := by
  unfold Repeat.step
  change (if dot c then
    if lo = 0 ∧ i+1 = i then none
    else star.run (lo-1) none (initial (i+1) cs) some else none) = _
  rw [ite_eq_right (show ¬(lo = 0 ∧ i+1 = i) from fun bad => Nat.succ_ne_self i bad.2)]

theorem longest (i : Nat) (xs t : Text) (all : xs.all dot = true) (stop : stops t = true) :
    star.run 0 none (initial i (xs ++ t)) some =
      some (initial (i+xs.length) t) := by
  induction xs generalizing i with
  | nil =>
    rw [star.greedy_branch (character_forward _) (by decide) rfl]
    cases t with
    | nil => rfl
    | cons c cs =>
      change ((!dot c) = true) at stop
      change (star.step star.run 0 none (initial i (c :: cs)) some <|> _) = _
      have no : dot c = false := by cases h : dot c <;> simp only [h, Bool.not_true, Bool.false_eq_true] at stop ⊢ <;> trivial
      rw [step,no]
      rfl
  | cons c cs ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp all
    rw [star.greedy_branch (character_forward _) (by decide) rfl,List.cons_append,step,
      a,ite_eq_left rfl]
    change (star.run 0 none (initial (i+1) (cs ++ t)) some <|> _) = _
    rw [ih _ b,List.length_cons,Nat.succ_add,Nat.add_succ]
    rfl

def rule (p : Class) (g y : Bool) : Rule :=
  ⟨.seq (.basic (.one p)) (.times 0 none true .dot),0,g,y,{}⟩

theorem selected {p : Class} (g y : Bool) (u : Nat) (xs t : Text)
    (accept : p.accepts false u = true) (all : xs.all dot = true) (stop : stops t = true) :
    (rule p g y).Selected (u :: (xs ++ t)) (.ofNat 0)
      (some ⟨initial 0 (u :: (xs ++ t)),initial (1+xs.length) t⟩) := by
  have zero : (rule p g y).header.start (.ofNat 0) = 0 := by
    rw [RegExpCore.Code.start]
    split
    · exact ArraySearch.length_nat (Nat.zero_le _)
    · rfl
  unfold Rule.Selected
  dsimp only
  rw [zero,ite_eq_left (Nat.zero_le _), List.drop_zero]
  apply Tried.found
  change (if p.accepts false u then star.run 0 none (initial 1 (xs ++ t)) some else none) = _
  rw [ite_eq_left accept]
  exact longest _ _ _ all stop

end JsProof.Objects.RegExpGreedyTail
