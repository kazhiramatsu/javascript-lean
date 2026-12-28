import ObjectRegExpLaws

/-! RegExpBuiltinExec lastIndex input. Every binary64 value with a
negative sign, including negative infinity and negative zero, starts
at zero. Positive indices compare at full ToLength precision. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpCore
open Values (Number Text Binary64)
open ArraySearch (limit toLength truncate)

theorem signed_start (p : Code) (m : Fin (Binary64.infinity+1)) :
    p.start (.signed true m) = 0 := by
  have zero : toLength (truncate (.signed true m)) = 0 := by
    unfold truncate
    rw [Number.finiteUnits]
    by_cases finite : m.val < Binary64.infinity
    · rw [ite_eq_left finite]
      change toLength (.signed true (Binary64.units m.val / 2^1074)) = 0
      cases Binary64.units m.val / 2^1074 <;> rfl
    · rw [ite_eq_right finite]
      rfl
  rw [Code.start,zero]
  split <;> rfl

theorem from_zero {p : Code} {v : Number} (s : Text) (zero : p.start v = 0) :
    p.seek s v = scan p 0 s := by
  rw [Code.seek,zero]
  dsimp only
  rw [ite_eq_left (Nat.zero_le _),List.drop_zero]

theorem negative_search (p : Code) (m : Fin (Binary64.infinity+1)) (s : Text) :
    p.seek s (.signed true m) = scan p 0 s := from_zero s (signed_start p m)

theorem exact_start {p : Code} (on : p.stateful = true) (small : n ≤ limit) :
    p.start (.ofNat n) = n := by
  rw [Code.start,ite_eq_left on,ArraySearch.length_nat small]

theorem large_miss {p : Code} (on : p.stateful = true) {s : Text}
    (above : s.length < n) (small : n ≤ limit) : p.Selected s (.ofNat n) none :=
  seek_iff.mp (p.beyond s (by rw [exact_start on small];exact above))

theorem infinite_miss {p : Code} (on : p.stateful = true) {s : Text}
    (short : s.length < limit) : p.Selected s .posInfinity none :=
  seek_iff.mp (p.beyond s (by rw [Code.start,ite_eq_left on];exact short))

theorem reset_beyond {S : Type} {ops : RegExpUnit.Ops S} {p : Code} {s : Text}
    {h t : Heap S} {i : ObjectId} {n : Number}
    (above : s.length < p.start n) (write : Written ops i 0 h (.normal true,t)) :
    p.Selected s n none ∧ Committed ops p s i none h (.normal none,t) := by
  have on : p.stateful = true := by
    cases enabled : p.stateful with
    | true => rfl
    | false =>
      rw [Code.start,enabled] at above
      exact False.elim (Nat.not_lt_zero _ above)
  exact ⟨seek_iff.mp (p.beyond s above),reset on write s⟩

end JsProof.Objects.RegExpCore
