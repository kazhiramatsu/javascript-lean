import ObjectRegExpRunPlus

/-! An anchored greedy repetition ^C+$ with no captures.
The trailing assertion rules out every possible shorter retry.
The leading assertion rules out every later starting position. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpWhole
open Values (Text)
open RegExpCore
open RegExpRunPlus (repeater)

def code (p : Class) : Code :=
  ⟨.seq (.position false) (.seq (.times 1 none true (.one p)) (.position true)),0,false,false,false⟩

def finish (x : Cursor) := anchor true x some

variable {p : Class}

theorem step (lo i c : Nat) (cs : Text) :
    (repeater p).step (repeater p).run lo none (initial i (c :: cs)) finish =
    if p.accepts false c then (repeater p).run (lo-1) none (initial (i+1) cs) finish else none := by
  unfold Repeat.step
  change (if p.accepts false c then
    if lo = 0 ∧ i+1 = i then none
    else (repeater p).run (lo-1) none (initial (i+1) cs) finish else none) = _
  rw [ite_eq_right (show ¬(lo = 0 ∧ i+1 = i) from fun bad => Nat.succ_ne_self i bad.2)]

theorem star (i : Nat) (xs : Text) :
    (repeater p).run 0 none (initial i xs) finish =
      if xs.all (p.accepts false) then some (initial (i + xs.length) []) else none := by
  induction xs generalizing i with
  | nil =>
    rw [(repeater p).greedy_branch (character_forward _) (by decide) rfl]
    rfl
  | cons c cs ih =>
    rw [(repeater p).greedy_branch (character_forward _) (by decide) rfl,step]
    cases first : p.accepts false c with
    | false => rw [List.all_cons,first];rfl
    | true =>
      rw [ite_eq_left rfl]
      change ((repeater p).run 0 none (initial (i+1) cs) finish <|> none) = _
      rw [ih,List.all_cons,first,List.length_cons,Nat.succ_add,Nat.add_succ]
      cases cs.all (p.accepts false) <;> rfl

def accepts (p : Class) (xs : Text) := !xs.isEmpty && xs.all (p.accepts false)

theorem attempt (xs : Text) :
    (code p).attempt 0 xs =
      if accepts p xs then some (initial xs.length []) else none := by
  change (repeater p).run 1 none (initial 0 xs) finish = _
  rw [(repeater p).equation (character_forward _)]
  cases xs with
  | nil => rfl
  | cons c cs =>
    change (repeater p).step (repeater p).run 1 none (initial 0 (c::cs)) finish = _
    rw [step]
    unfold accepts
    rw [List.all_cons,List.length_cons]
    cases p.accepts false c with
    | false => rfl
    | true =>
      rw [ite_eq_left rfl,star,Nat.add_comm]
      rfl

theorem later (i : Nat) (xs : Text) : scan (code p) (i+1) xs = none := by
  induction xs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    rw [scan,show (code p).attempt (i+1) (c::cs) = none by rfl]
    exact ih (i+1)

def result (p : Class) (xs : Text) : RegExpCore.Result :=
  if accepts p xs then some ⟨initial 0 xs,initial xs.length []⟩ else none

theorem exact_scan (p : Class) (xs : Text) : scan (code p) 0 xs = result p xs := by
  cases xs with
  | nil => rfl
  | cons c cs =>
    rw [scan,attempt,result]
    cases accepts p (c::cs) with
    | true => rfl
    | false => exact later 0 cs

end JsProof.Objects.RegExpWhole
