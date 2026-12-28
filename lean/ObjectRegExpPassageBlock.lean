import ObjectRegExpPassage

/-! A segment owns a set of starting positions. An attempted
match sees all later segments. When it succeeds across a boundary,
the number of already consumed units is carried to the next one. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpPassage
open Values (Text)
open RegExpCore (Code Cursor Before initial)
open ArraySearch (limit)

def scan (p : Code) (later : Text) : Nat → Nat → Text → Option (Nat × Nat)
  | _,skip,[] => some (skip,0)
  | i,skip+1,_ :: rest => scan p later (i+1) skip rest
  | i,0,u :: rest =>
    match tryAt p i (u :: (rest ++ later)) with
    | none => scan p later (i+1) 0 rest
    | some x =>
      if i < x.index then do
        let (next,count) ← scan p later (i+1) (x.index-(i+1)) rest
        return (next,count+1)
      else none

variable {p : Code} {block later : Text} {i skip out n m : Nat}

theorem suffix {x y : Cursor} (before : Before x y) :
    x.rest.drop (y.index - x.index) = y.rest := by
  obtain ⟨used,rest,endAt⟩ := before
  rw [endAt,rest,Nat.add_sub_cancel_left,List.drop_left]

theorem after_one {x : Cursor} {u : Nat} {s : Text}
    (before : Before (initial i (u::s)) x) (less : i < x.index) :
    s.drop (x.index-(i+1)) = x.rest := by
  have sub : x.index-i = x.index-(i+1)+1 := by
    apply Nat.sub_eq_of_eq_add
    rw [Nat.add_assoc,Nat.add_comm 1]
    exact (Nat.sub_add_cancel less).symm
  have rest : (u::s).drop (x.index-i) = x.rest := suffix before
  rw [sub,List.drop_succ_cons] at rest
  exact rest

theorem segment (small : (block ++ later).length ≤ limit)
    (ok : scan p later i skip block = some (out,n))
    (tail : Walk p (i + block.length + out) (later.drop out) m) :
    Walk p (i+skip) ((block ++ later).drop skip) (n+m) := by
  induction block generalizing i skip n with
  | nil =>
    cases ok
    rw [Nat.zero_add]
    exact tail
  | cons u cs ih =>
    rw [List.cons_append,List.length_cons] at small
    rw [List.length_cons,Nat.add_succ,← Nat.succ_add] at tail
    have within := Nat.le_of_succ_le small
    cases skip with
    | succ skip =>
      rw [List.cons_append,List.drop_succ_cons,Nat.add_succ,← Nat.succ_add]
      exact ih within ok tail
    | zero =>
      rw [List.cons_append,List.drop_zero,Nat.add_zero]
      rw [scan,same_attempt (s := u :: (cs ++ later)) _ _ small] at ok
      split at ok
      next fail => exact .miss fail (ih within (skip := 0) ok tail)
      next x hit =>
        split at ok
        next less =>
          obtain ⟨⟨next,count⟩,step,done⟩ := Assign.bind_some_iff.mp ok
          cases done
          have rest := ih within step tail
          rw [Nat.add_sub_cancel' less,after_one (RegExpCore.matched hit) less] at rest
          rw [Nat.succ_add]
          exact .found hit less rest
        next => cases ok

theorem blocked {x : Cursor} (same : tryAt p i (u :: (block ++ later)) = some x)
    (fixed : x.index = i) : scan p later i 0 (u :: block) = none := by
  rw [scan,same];dsimp only
  rw [fixed,ite_eq_right (Nat.lt_irrefl _)]

end JsProof.Objects.RegExpPassage
