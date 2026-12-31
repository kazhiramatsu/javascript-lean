import ObjectRegExpShortInputBound

/-! A regex with a mandatory consuming prefix fails at every candidate
position when even the whole subject is shorter than the minimum. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 2400000
namespace JsProof.Objects.RegExpShortInput
open Values (Text Number)
open RegExpCore (Matcher Continue Cursor Repeat Pattern initial)
open RegExpContext (Rule Term Modes compile Tried)

theorem exhausted (m : Matcher) (limit : Nat)
    (reject : ∀ i t, List.length t ≤ limit → m (initial i t) some = none)
    (i : Nat) (rest : Text) (short : rest.length ≤ limit) (sticky : Bool) :
    Tried m sticky i rest none := by
  induction rest generalizing i with
  | nil => exact .final (reject _ _ short)
  | cons c cs ih =>
    cases sticky with
    | true => exact .blocked (reject _ _ short) rfl
    | false =>
      exact .retry (reject _ _ short) rfl (ih _ (Nat.le_trans (Nat.le_succ _) short))

def leading (lo : Nat) (hi : Option Nat) (greedy : Bool) (part tail : Term) :=
  Term.seq (.times lo hi greedy part) tail

theorem candidate {s : Text} {m : Modes} {part : Term}
    (step : Consumes (compile s m part)) (bounds : Enough lo hi)
    {x : Cursor} (short : x.rest.length < lo) (greedy : Bool) (tail : Term) (k : Continue) :
    compile s m (leading lo hi greedy part tail) x k = none := by
  let r : Repeat := ⟨compile s m part,part.slots,greedy⟩
  exact (cutoff (r:=r) step bounds short (fun y => compile s m tail y k)).1

theorem rejected {p : Rule} {part tail : Term} {s : Text}
    (shape : p.body = leading lo hi greedy part tail)
    (step : Consumes (compile s p.modes part)) (bounds : Enough lo hi)
    (short : s.length < lo) (start : Number) : p.Selected s start none := by
  unfold Rule.Selected
  dsimp only
  split
  · rw [shape]
    apply exhausted _ s.length
    · intro i t small
      exact candidate step bounds (x := initial i t) (Nat.lt_of_le_of_lt small short)
        greedy tail some
    · rw [List.length_drop]
      exact Nat.sub_le _ _
  · rfl

theorem misses {p : Rule} {part tail : Term} {s : Text}
    (shape : p.body = leading lo hi greedy part tail)
    (step : Consumes (compile s p.modes part)) (bounds : Enough lo hi)
    (short : s.length < lo) (start : Number) : p.search s start = none :=
  RegExpContext.search_iff.mpr (rejected shape step bounds short start)

end JsProof.Objects.RegExpShortInput
