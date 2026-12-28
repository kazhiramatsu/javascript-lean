import ObjectRegExpResult
import ObjectStringReplace

/-! ECMA-262 (2025) §22.1.3.19.1. Scan exactly one replacement
reference. Numeric slots start at one. A missing second digit or
a two-digit index beyond the list causes the second unit to remain
in the input. Named references stop at the first closing bracket. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpReplace
open Values (Text)
open Strings.Replacement (reference)

def numbered : Captures → Nat → Option Text
  | _,0 | [],_ => none
  | x :: _,1 => some (x.getD [])
  | _ :: xs,n+2 => numbered xs (n+1)

theorem numbered_iff (cs : Captures) (n : Nat) :
    (numbered cs n).isSome = true ↔ 1 ≤ n ∧ n ≤ cs.length := by
  induction cs generalizing n with
  | nil =>
    cases n with
    | zero => exact ⟨fun h => (by cases h),fun h => by cases h.1⟩
    | succ => exact ⟨fun h => (by cases h),fun h => by cases h.2⟩
  | cons x xs ih =>
    cases n with
    | zero => exact ⟨fun h => (by cases h),fun h => by cases h.1⟩
    | succ n =>
      cases n with
      | zero => exact ⟨fun _ => ⟨Nat.le_refl 1,Nat.succ_le_succ (Nat.zero_le _)⟩,fun _ => rfl⟩
      | succ n =>
        rw [numbered,ih,List.length_cons]
        exact ⟨fun h => ⟨Nat.le_trans h.1 (Nat.le_succ _),Nat.succ_le_succ h.2⟩,
          fun h => ⟨Nat.succ_le_succ (Nat.zero_le _),Nat.le_of_succ_le_succ h.2⟩⟩

def closing : Text → Option (Text × Text)
  | [] => none
  | u :: us =>
    if u = 62 then some ([],us)
    else (closing us).map fun p => (u :: p.1,p.2)

theorem first_close (ok : closing input = some (name,rest)) :
    input = name ++ 62 :: rest ∧ 62 ∉ name ∧ rest.length < input.length := by
  induction input generalizing name with
  | nil => cases ok
  | cons d ds ih =>
    rw [closing] at ok
    split at ok
    next yes =>
      cases ok
      subst d
      exact ⟨rfl,fun no => (by cases no),Nat.lt_succ_self _⟩
    next ne =>
      obtain ⟨⟨a,r⟩,next,done⟩ := Assign.map_some ok
      cases done
      obtain ⟨eq,absent,small⟩ := ih next
      refine ⟨congrArg (List.cons d) eq,?_,Nat.lt_succ_of_lt small⟩
      intro bad
      cases bad with
      | head => exact ne rfl
      | tail _ h => exact absent h

inductive Piece where
  | fixed (text : Text)
  | field (id : ObjectId) (name : Text)

def digit (c : Nat) := decide (48 ≤ c ∧ c ≤ 57)

def digits (cs : Captures) (d : Nat) (tail : Text) : Piece × Text :=
  let one := ((numbered cs (d-48)).getD [36,d])
  match tail with
  | [] => (.fixed one,[])
  | k :: rest =>
    match if digit k then numbered cs ((d-48)*10+(k-48)) else none with
    | some two => (.fixed two,rest)
    | none => (.fixed one,k :: rest)

theorem two_digits (valid : digit k = true)
    (found : numbered cs ((d-48)*10+(k-48)) = some cap) :
    digits cs d (k :: tail) = (.fixed cap,tail) := by
  rw [digits,ite_eq_left valid,found]

theorem fallback_digit (missing : numbered cs ((d-48)*10+(k-48)) = none) :
    digits cs d (k :: tail) = (.fixed ((numbered cs (d-48)).getD [36,d]),k :: tail) := by
  rw [digits,missing]
  cases digit k <;> rfl

def pick (s : Text) (m : Material) (groups : Option ObjectId)
    (c : Nat) (tail : Text) : Piece × Text :=
  if c = 36 then
    match tail with
    | [] => (.fixed [36],[])
    | d :: xs =>
      if digit d then digits m.captures d xs
      else if d = 60 then
        match groups,closing xs with
        | some i,some (name,rest) => (.field i name,rest)
        | _,_ => (.fixed [36,60],xs)
      else (.fixed (reference s m.matched m.position d),xs)
  else (.fixed [c],tail)

theorem digits_bound (cs : Captures) (d : Nat) (tail : Text) :
    (digits cs d tail).2.length ≤ tail.length := by
  cases tail with
  | nil => exact Nat.le_refl _
  | cons k rest =>
    rw [digits]
    split
    · exact Nat.le_succ _
    · exact Nat.le_refl _

theorem consumes (s : Text) (m : Material) (groups : Option ObjectId) (c : Nat) (tail : Text) :
    (pick s m groups c tail).2.length ≤ tail.length := by
  unfold pick
  split
  next =>
    cases tail with
    | nil => exact Nat.le_refl _
    | cons d xs =>
      dsimp only
      split
      next => exact Nat.le_trans (digits_bound ..) (Nat.le_succ _)
      next =>
        split
        next =>
          split
          next _ _ _ _ hit => exact Nat.le_trans (Nat.le_of_lt (first_close hit).2.2) (Nat.le_succ _)
          next => exact Nat.le_succ _
        next => exact Nat.le_succ _
  next => exact Nat.le_refl _

end JsProof.Objects.RegExpReplace
