import ObjectRegExpCompile

/-!
A sufficient criterion for successful forward matching. For any extra
suffix and continuation willing to accept a cursor at the designated
boundary, some continuation invocation succeeds. Earlier alternatives
may succeed first. This relation makes no claim about the final captures.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Objects.RegExpCore.Consumption
open Values (Text)

def extent (x : Cursor) := x.index + x.rest.length

def Consumes (m : Matcher) (atStart : Bool) (s t : Text) : Prop :=
  ∀ (tail : Text) (x : Cursor) (k : Continue), (atStart = true → x.index = 0) →
    x.rest = s ++ tail →
    (∀ y, y.rest = t ++ tail → extent y = extent x → (k y).isSome = true) →
    (m x k).isSome = true

variable {a b : Matcher} {s t u : Text} {start : Bool}

theorem left {m n : Answer} (yes : m.isSome = true) : (m <|> n).isSome = true := by
  cases m with
  | none => cases yes
  | some => exact yes

theorem right {m n : Answer} (yes : n.isSome = true) : (m <|> n).isSome = true := by
  cases m with
  | none => exact yes
  | some => rfl

theorem skip (start : Bool) (s : Text) : Consumes epsilon start s s :=
  fun _ x _ _ rest next => next x rest rfl

theorem beginAt (s : Text) : Consumes (anchor false) true s s := by
  intro tail x k ix rest next
  have test : position false x = true := by rw [position,ix rfl]; rfl
  rw [anchor,ite_eq_left test]
  exact next x rest rfl

theorem atom {test : Nat → Bool} {u : Nat} (hit : test u = true) :
    Consumes (character test) start (u :: s) s := by
  intro tail x k _ rest next
  rw [character,rest]
  change (if test u then k (x.advance (s ++ tail)) else none).isSome = true
  rw [ite_eq_left hit]
  refine next _ rfl ?_
  change x.index+1+(s++tail).length = x.index+x.rest.length
  rw [rest,List.cons_append,List.length_cons,Nat.add_assoc,Nat.add_comm 1]

theorem seq (first : Consumes a start s t) (second : Consumes b false t u) :
    Consumes (sequence a b) start s u := by
  intro tail x k ix rest next
  refine first tail x (fun y => b y k) ix rest ?_
  intro y after eq
  exact second tail y k (fun h => by cases h) after
    (fun z rem same => next z rem (same.trans eq))

theorem alt_left (first : Consumes a start s t) (b : Matcher) :
    Consumes (either a b) start s t :=
  fun tail x k ix rest next => left (first tail x k ix rest next)

theorem alt_right (a : Matcher) (second : Consumes b start s t) :
    Consumes (either a b) start s t :=
  fun tail x k ix rest next => right (second tail x k ix rest next)

theorem group (i : Nat) (body : Consumes a start s t) :
    Consumes (capture i a) start s t :=
  fun tail x k ix rest next => body tail x (fun y => k (x.store i y)) ix rest
    (fun y leftover eq => next (x.store i y) leftover eq)

variable {r : Repeat} {lo : Nat} {hi : Option Nat}

theorem zero (ok : Forward r.body) (start : Bool) (s : Text) :
    Consumes (r.run 0 (some 0)) start s s := by
  intro tail x k _ rest next
  rw [Repeat.equation ok,Repeat.frame,ite_eq_left rfl]
  exact next x rest rfl

theorem required (ok : Forward r.body) (room : hi ≠ some 0)
    (head : Consumes r.body start s t) (rest : Consumes (r.run lo (decrease hi)) false t u) :
    Consumes (r.run (lo+1) hi) start s u := by
  intro tail x k ix eq next
  rw [Repeat.equation ok,Repeat.frame,ite_eq_right room,ite_eq_left (Nat.succ_ne_zero lo)]
  unfold Repeat.step
  apply head tail (x.clear r.slots) _ ix eq
  intro y after same
  rw [ite_eq_right (fun h => Nat.succ_ne_zero lo h.1)]
  exact rest tail y k (fun h => by cases h) after
    (fun z rem h => next z rem (h.trans same))

theorem stop (ok : Forward r.body) (greedy : r.greedy = true)
    (room : hi ≠ some 0) (start : Bool) (s : Text) :
    Consumes (r.run 0 hi) start s s := by
  intro tail x k _ eq next
  rw [Repeat.greedy_branch ok room greedy]
  exact right (next x eq rfl)

theorem another (ok : Forward r.body) (greedy : r.greedy = true) (room : hi ≠ some 0)
    (head : Consumes r.body start s t) (moves : s.length ≠ t.length)
    (rest : Consumes (r.run 0 (decrease hi)) false t u) : Consumes (r.run 0 hi) start s u := by
  intro tail x k ix eq next
  rw [Repeat.greedy_branch ok room greedy]
  apply left
  unfold Repeat.step
  apply head tail (x.clear r.slots) _ ix eq
  intro y after same
  have ne : y.index ≠ x.index := by
    intro h
    change y.index+y.rest.length = x.index+x.rest.length at same
    rw [h,eq,after,List.length_append,List.length_append] at same
    exact moves (Nat.add_right_cancel (Nat.add_left_cancel same)).symm
  rw [ite_eq_right (fun h => ne h.2)]
  exact rest tail y k (fun h => by cases h) after
    (fun z rem h => next z rem (h.trans same))

end JsProof.Objects.RegExpCore.Consumption
