import FlowPropertyWalk
import ObjectRegExpEscapeMatcher

/-! The legacy alphabet advances one code unit. Both Unicode alphabets
    inspect at most two units and consume precisely the point's encoding. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.EscapeMatcher
open Objects EscapedClasses
open RegExpFold (Alphabet)
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine Code effect sequence)
open JsProof.RegExp.Property.FlowMatch (peek peek_eq)

def front : Alphabet → Text → Option Nat
  | .units => List.head?
  | .unicode | .sets => peek

theorem front_eq (m s) : front m s = headPoint m s := by
  cases m with
  | units => rfl
  | unicode | sets => exact peek_eq _

def take (m : Alphabet) (s : Text) : Option (Nat × Text) := do
  let n ← front m s
  let units := consumed m n
  if s.take units.length = units then some (n,s.drop units.length) else none

theorem take_iff {m n s r} : take m s = some (n,r) ↔ Step m s n r := by
  rw [take,front_eq]
  constructor
  · intro done
    obtain ⟨k,first,next⟩ := Assign.bind_some_iff.mp done
    dsimp only at next
    by_cases ok : s.take (consumed m k).length = consumed m k
    · rw [ite_eq_left ok] at next
      cases next
      have both := List.take_append_drop (consumed m n).length s
      rw [ok] at both
      exact ⟨first,both.symm⟩
    rw [ite_eq_right ok] at next
    cases next
  rintro ⟨first,split⟩
  rw [first,Option.bind_eq_bind,Option.bind_some]
  dsimp only
  rw [split,List.take_left,List.drop_left,ite_eq_left rfl]

theorem progress {m s n r} (next : Step m s n r) : r.length < s.length := by
  have positive : 0 < (consumed m n).length := by
    cases m with
    | units => exact Nat.zero_lt_succ 0
    | unicode | sets =>
      change 0 < (Text.encode n).length
      rw [Text.encode]
      by_cases low : n < 65536
      · rw [ite_eq_left low]; exact Nat.zero_lt_succ _
      rw [ite_eq_right low]
      exact Nat.zero_lt_succ _
  rw [next.split,List.length_append,Nat.add_comm]
  exact Nat.lt_add_of_pos_right positive

def includes (e : Escape) (n : Nat) : Bool :=
  decide (n < 0x110000) && decide (e.kind.test n = !e.negative)

theorem includes_iff {e n} : includes e n = true ↔ Escape.includes e n := by
  rw [includes,Bool.and_eq_true_iff,decide_eq_true_eq,decide_eq_true_eq]
  exact Iff.rfl

end JsProof.Flow.EscapeMatcher
