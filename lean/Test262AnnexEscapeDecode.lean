import Test262AnnexEscapeUnit

/-!
A malformed percent sign consumes exactly itself. The next unit can begin a valid escape. The one-step relation proves a length budget for every input and preserves UTF-16 validity without attempting to combine surrogates.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexEscape
open JsProof.Values (Text)
open UriCodec (hex octet octet_escape octet_lt)

inductive Piece : Text → Nat → Text → Prop where
  | pair (hit : octet a b = some u) : Piece (a::b::rest) u rest
  | quad (hit : four a b c d = some u) : Piece (117::a::b::c::d::rest) u rest

theorem piece {xs u rest} (hit : marker xs = some (u,rest)) : Piece xs u rest := by
  cases xs with
  | nil => cases hit
  | cons a xs =>
    rw [marker] at hit
    split at hit
    next yes =>
      subst a
      match xs with
      | a::b::c::d::tail =>
        rw [tail4] at hit
        cases h : four a b c d <;> rw [h] at hit <;> cases hit
        exact .quad h
      | [] | [_] | [_,_] | [_,_,_] => cases hit
    next =>
      cases xs with
      | nil => cases hit
      | cons b tail =>
        rw [tail2] at hit
        cases h : octet a b <;> rw [h] at hit <;> cases hit
        exact .pair h

theorem Piece.step_eq {xs u rest} (p : Piece xs u rest) : step 37 xs = (u,rest) := by
  cases p with
  | pair h => exact short h _
  | quad h => exact long h _

inductive Reads : Nat → Text → Nat → Text → Prop where
  | ordinary (other : u ≠ 37) : Reads u xs u xs
  | bad (notHex : marker xs = none) : Reads 37 xs 37 xs
  | translated (hexes : Piece xs u rest) : Reads 37 xs u rest

theorem reads_iff {u xs v rest} : step u xs = (v,rest) ↔ Reads u xs v rest := by
  constructor
  · intro ok
    by_cases yes : u = 37
    · subst u
      cases m : marker xs with
      | none =>
        rw [malformed m] at ok
        cases ok
        exact .bad m
      | some pair =>
        obtain ⟨x,t⟩ := pair
        rw [(piece m).step_eq] at ok
        cases ok
        exact .translated (piece m)
    · rw [copied yes] at ok
      cases ok
      exact .ordinary yes
  · intro r
    cases r with
    | ordinary h => exact copied h _
    | bad h => exact malformed h
    | translated h => exact h.step_eq

theorem Reads.smaller {u xs v rest} (r : Reads u xs v rest) : rest.length ≤ xs.length := by
  cases r with
  | ordinary | bad => exact Nat.le_refl _
  | translated h =>
    cases h with
    | pair => exact Nat.le_add_right _ 2
    | quad => exact Nat.le_add_right _ 5

theorem validTail {u : Nat} {xs : Text} (h : Text.Valid (u::xs)) : Text.Valid xs :=
  fun v m => h v (.tail _ m)

theorem Reads.valid {u xs v rest} (r : Reads u xs v rest) (h : Text.Valid (u::xs)) :
    v < 65536 ∧ Text.Valid rest := by
  cases r with
  | ordinary | bad => exact ⟨h _ (.head _),validTail h⟩
  | translated p =>
    cases p with
    | pair hit =>
      exact ⟨Nat.lt_trans (octet_lt hit) (by decide),validTail (validTail (validTail h))⟩
    | quad hit =>
      exact ⟨four_lt hit,validTail (validTail (validTail (validTail (validTail (validTail h)))))⟩

def walk : Nat → Text → Text
  | 0, _ | _+1,[] => []
  | k+1,u::xs =>
    let (v,rest) := step u xs
    v::walk k rest

def unescape (s : Text) := walk s.length s

inductive Decodes : Text → Text → Prop where
  | nil : Decodes [] []
  | cons (chunk : Reads u xs v rest) (tail : Decodes rest output) :
      Decodes (u::xs) (v::output)

theorem enough {s : Text} {k : Nat} (budget : s.length ≤ k) :
    Decodes s (walk k s) := by
  induction k generalizing s with
  | zero =>
    cases s with
    | nil => exact .nil
    | cons => cases budget
  | succ k ih =>
    cases s with
    | nil => exact .nil
    | cons u xs =>
      obtain ⟨v,rest,eq⟩ : ∃ v rest, step u xs = (v,rest) :=
        ⟨(step u xs).1,(step u xs).2,rfl⟩
      have chunk := reads_iff.mp eq
      rw [walk,eq]
      exact .cons chunk (ih (Nat.le_trans chunk.smaller (Nat.le_of_succ_le_succ budget)))

theorem Decodes.run {s output} (d : Decodes s output) {k} (budget : s.length ≤ k) :
    walk k s = output := by
  induction d generalizing k with
  | nil => cases k <;> rfl
  | cons chunk tail ih =>
    cases k with
    | zero => cases budget
    | succ k =>
      rw [walk,reads_iff.mpr chunk]
      exact congrArg (List.cons _) (ih (Nat.le_trans chunk.smaller (Nat.le_of_succ_le_succ budget)))

theorem unescape_iff {s output} : unescape s = output ↔ Decodes s output :=
  ⟨fun h => h ▸ enough (Nat.le_refl _),fun d => d.run (Nat.le_refl _)⟩

theorem Decodes.valid {s output} (d : Decodes s output) (h : Text.Valid s) : Text.Valid output := by
  induction d with
  | nil => exact h
  | cons chunk tail ih =>
    obtain ⟨small,valid⟩ := chunk.valid h
    intro x hit
    cases hit with
    | head => exact small
    | tail _ m => exact ih valid _ m

theorem Decodes.bounded {s t} (d : Decodes s t) : t.length ≤ s.length := by
  induction d with
  | nil => exact Nat.le_refl _
  | cons piece tail ih => exact Nat.succ_le_succ (Nat.le_trans ih piece.smaller)

end JsProof.Test262.AnnexEscape
