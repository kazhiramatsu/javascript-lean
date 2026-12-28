import ObjectRegExpBackward

/-! A greedy class inside backward lookbehind uses RepeatMatcher
without an outer fallback. Its captures are stored in source order. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpBehind
open Values (Text)
open RegExpCore (Cursor Matcher Continue Forward Repeat character character_forward Before)

def runOf (p : Nat → Bool) : Repeat := ⟨character p,[],true⟩

def put (x : Cursor) (i : Nat) (y : Cursor) : Cursor :=
  {y with captures := (i,(x.substring y).reverse) :: y.captures}

def captureRun (p : Nat → Bool) (i : Nat) : Matcher := fun x k =>
  (runOf p).run 1 none x (fun y => k (put x i y))

theorem stored (x y : Cursor) (i : Nat) : (put x i y).slot i = some (x.substring y).reverse := by
  simp only [Cursor.slot,put,List.find?_cons,show (i == i) = true from Nat.beq_refl i,Option.map]

theorem source_order (x y : Cursor) (s : Text) (i : Nat) (read : Before (start s x) y) :
    ∃ w, (put (start s x) i y).slot i = some w ∧ s.take x.index = y.rest.reverse ++ w := by
  refine ⟨_,stored _ y i,?_⟩
  have eq := congrArg List.reverse read.consumed.1
  rw [List.reverse_append] at eq
  change _ = (s.take x.index).reverse.reverse at eq
  rw [List.reverse_reverse] at eq
  exact eq.symm

inductive Longest (p : Nat → Bool) : Cursor → Cursor → Prop where
  | empty : x.rest = [] → Longest p x x
  | stop : x.rest = c :: cs → p c = false → Longest p x x
  | more : x.rest = c :: cs → p c = true → Longest p (x.advance cs) y → Longest p x y

variable {x y : Cursor} {p : Nat → Bool}

theorem Longest.before (r : Longest p x y) : Before x y := by
  induction r with
  | empty | stop => exact .refl _
  | more eq _ _ ih => exact (RegExpCore.one_unit eq).trans ih

theorem longest (p : Nat → Bool) (x : Cursor) : ∃ y, Longest p x y := by
  induction eq : x.rest generalizing x with
  | nil => exact ⟨x,.empty eq⟩
  | cons c cs ih =>
    cases yes : p c with
    | false => exact ⟨x,.stop eq yes⟩
    | true =>
      obtain ⟨y,rest⟩ := ih (x.advance cs) rfl
      exact ⟨y,.more eq yes rest⟩

private theorem no_clear (x : Cursor) : x.clear [] = x := by
  have same (cs : List (Nat × Text)) :
      cs.filter (fun a => !([] : List Nat).contains a.1) = cs := by
    induction cs with
    | nil => rfl
    | cons c cs ih => exact congrArg (List.cons c) ih
  rw [Cursor.clear,same]

private theorem one (p : Nat → Bool) (lo : Nat) (x : Cursor) (k : Continue) :
    (runOf p).step (runOf p).run lo none x k =
    match x.rest with
    | [] => none
    | c :: cs => if p c then (runOf p).run (lo-1) none (x.advance cs) k else none := by
  dsimp only [Repeat.step,runOf,character,RegExpCore.decrease,Option.map]
  rw [no_clear]
  cases x.rest with
  | nil => rfl
  | cons c cs =>
    dsimp only
    have never : ¬(lo = 0 ∧ (x.advance cs).index = x.index) := fun bad => Nat.succ_ne_self _ bad.2
    rw [ite_eq_right never]

theorem Longest.greedy (r : Longest p x y) (g : Cursor → Cursor) :
    (runOf p).run 0 none x (fun u => some (g u)) = some (g y) := by
  induction r with
  | empty eq =>
    rw [(runOf p).greedy_branch (character_forward p) (by simp) rfl,one,eq];rfl
  | stop eq fail =>
    rw [(runOf p).greedy_branch (character_forward p) (by simp) rfl,one,eq]
    dsimp only
    rw [fail];rfl
  | more eq hit _ ih =>
    rw [(runOf p).greedy_branch (character_forward p) (by simp) rfl,one,eq]
    dsimp only
    rw [ite_eq_left hit,ih];rfl

theorem fixed_capture (eq : x.rest = c :: cs) (hit : p c = true)
    (r : Longest p (x.advance cs) y) (i : Nat) :
    captureRun p i x some = some (put x i y) := by
  rw [captureRun,(runOf p).equation (character_forward p),Repeat.frame,
    ite_eq_right (by simp),ite_eq_left (by decide),one,eq]
  dsimp only
  rw [ite_eq_left hit]
  exact r.greedy (put x i)

theorem no_retry (eq : (start s x).rest = c :: cs) (hit : p c = true)
    (r : Longest p ((start s x).advance cs) y)
    (failed : k (RegExpContext.reset x (put (start s x) i y)) = none) :
    assertion s true (captureRun p i) x k = none :=
  atomic (fixed_capture eq hit r i) failed

end JsProof.Objects.RegExpBehind
