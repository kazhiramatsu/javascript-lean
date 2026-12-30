import ObjectRegExpNamedRun

/-! BackreferenceMatcher compares decoded characters, then the
publisher restores code units. No BMP value at the start of a
capture can consume half a paired surrogate from the subject. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpPointBackref
open Values (Text)
open RegExpCore (Cursor Continue)
open RegExpContext (reference consume Consumed canonical)
open RegExpNamedContext (alphabet)

theorem first_exact {x y : Cursor} (hit : Consumed false (u::us) x y) :
    ∃ rest, x.rest = u::rest := by
  cases hit with
  | next first same _ =>
    change u = _ at same
    exact ⟨_,by rw [first,same];rfl⟩

theorem pair_blocked {x : Cursor} {u v a n : Nat} {xs s : Text}
    (first : x.slot n = some (a::xs)) (bmp : a < 0x10000)
    (pair : Text.SurrogatePair u v) (atPair : x.rest = alphabet true (u::v::s))
    (k : Continue) : reference false n x k = none := by
  cases h : reference false n x k with
  | none => rfl
  | some y =>
    obtain ⟨_,consumed,_⟩ := RegExpContext.reference_iff.mp h
    rw [first] at consumed
    obtain ⟨rest,matched⟩ := first_exact consumed
    have paired := (RegExpUnicode.paired pair s).1
    rw [atPair] at matched
    have eq : Text.pairPoint u v = a := (List.cons.inj (paired.symm.trans matched)).1
    exact False.elim (Nat.not_lt_of_ge (eq ▸ (Text.pairPoint_range pair).1) bmp)

theorem consume_one {x : Cursor} (first : x.rest = c::rest) :
    consume false [c] x = some (x.advance rest) := by
  rw [consume,first]
  exact ite_eq_left rfl

theorem unit_consumed {x : Cursor} (here : x.rest = alphabet false (u::v::s)) :
    consume false [u] x = some (x.advance (v::s)) :=
  consume_one here

end JsProof.Objects.RegExpPointBackref
