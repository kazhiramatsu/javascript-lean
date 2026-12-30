import ObjectRegExpSearch

/-! Greedy + on one character predicate between two sentinels. This
operates on code points and uses the ordinary RepeatMatcher with an
empty capture set. The accepted interval is nonempty and maximal. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpRunPlus
open Values (Text)
open RegExpCore (initial Repeat Class Code Hit Forward character character_forward
  Scanned scan scan_iff)

def repeater (p : Class) : Repeat := ⟨character (p.accepts false),[],true⟩

def code (p : Class) : Code := ⟨.times 1 none true (.one p),0,false,false,false⟩

def hit (xs : Text) (right : Nat) : Hit :=
  ⟨initial 1 (xs ++ [right]),initial (1+xs.length) [right]⟩

variable {p : Class}

theorem step (lo i c : Nat) (cs : Text) :
    (repeater p).step (repeater p).run lo none (initial i (c :: cs)) some =
    if p.accepts false c then (repeater p).run (lo-1) none (initial (i+1) cs) some else none := by
  unfold Repeat.step
  change (if p.accepts false c then
    if lo = 0 ∧ i+1 = i then none
    else (repeater p).run (lo-1) none (initial (i+1) cs) some else none) = _
  rw [ite_eq_right (show ¬(lo = 0 ∧ i+1 = i) from fun bad => Nat.succ_ne_self i bad.2)]

theorem first (i c : Nat) (cs : Text) :
    (code p).attempt i (c :: cs) =
      if p.accepts false c then (repeater p).run 0 none (initial (i+1) cs) some else none := by
  change (repeater p).run 1 none _ _ = _
  rw [(repeater p).equation (character_forward _)]
  exact step 1 i c cs

theorem rest (i : Nat) (yes : ∀ n ∈ xs, p.accepts false n = true)
    (no : p.accepts false right = false) :
    (repeater p).run 0 none (initial i (xs ++ [right])) some =
      some (initial (i+xs.length) [right]) := by
  induction xs generalizing i with
  | nil =>
    rw [(repeater p).greedy_branch (character_forward _) (by decide) rfl]
    change ((repeater p).step (repeater p).run 0 none (initial i [right]) some <|> _) = _
    rw [step,no]
    rfl
  | cons c cs ih =>
    rw [(repeater p).greedy_branch (character_forward _) (by decide) rfl,List.cons_append,step,
      yes c (.head _),ite_eq_left rfl]
    change ((repeater p).run 0 none (initial (i+1) (cs ++ [right])) some <|> _) = _
    rw [ih _ (fun n mem => yes n (.tail c mem)),List.length_cons,Nat.succ_add,Nat.add_succ]
    rfl

theorem scanned (yes : ∀ n ∈ c :: cs, p.accepts false n = true)
    (skip : p.accepts false left = false) (stop : p.accepts false right = false) :
    Scanned (code p) 0 (left :: (c :: cs) ++ [right]) (some (hit (c :: cs) right)) := by
  refine .retry ?_ rfl (.found ?_)
  · rw [first,skip];rfl
  · change (code p).attempt 1 (c :: (cs ++ [right])) = some (initial (1 + (c :: cs).length) [right])
    rw [first,yes c (.head _),ite_eq_left rfl,rest _ (fun n mem => yes n (.tail c mem)) stop]
    rw [List.length_cons,Nat.succ_add,Nat.add_succ]

end JsProof.Objects.RegExpRunPlus
