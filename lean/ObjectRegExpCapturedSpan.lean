import ObjectRegExpFinalCapture

/-! Derive a terminal capture's actual index pair from its stored
substring and exit cursor. This derivation also handles duplicate
substring text elsewhere in the input, since no lookup by text is used. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpTerminal
open RegExpCore
open RegExpIndices (Span)

def portion (z : Cursor) :=
  (z.slot 1).map fun s => Span.mk (z.index - s.length) z.index

inductive Located (x : Cursor) : Cursor → Option Span → Prop where
  | absent : x.slot 1 = none → Located x x none
  | segment : Before x y → (x.store 1 y).slot 1 = some (x.substring y) →
      Located x (x.store 1 y) (some ⟨x.index,y.index⟩)

theorem Ended.exact (hit : Ended x z) : Located x z (portion z) := by
  cases hit with
  | missed empty => rw [portion,empty];exact .absent empty
  | @captured y prior =>
    have stored := x.stored y 1
    rw [portion,stored]
    change Located x (x.store 1 y)
      (some ⟨y.index - (x.substring y).length,y.index⟩)
    rw [prior.consumed.2,Nat.sub_sub_self prior.bounded.1]
    exact .segment prior stored

theorem Located.bounds {x z : Cursor} {a : Span}
    (yes : Located x z (some a)) :
    a.first = x.index ∧ a.limit = z.index ∧ a.first ≤ a.limit ∧
      z.slot 1 = some (x.substring z) := by
  cases yes with
  | segment prior stored => exact ⟨rfl,rfl,prior.bounded.1,stored⟩

inductive Layout (p : Code) : Prop where
  | none : p.captures = 0 → Layout p
  | single : p.captures = 1 → p.pattern = tail body opt → Layout p
  | afterUnit : p.captures = 1 → p.pattern = .seq (.one c) (tail body opt) → Layout p

def After (a : Hit) := ∃ x, Before a.start x ∧ Located x a.stop (portion a.stop)

theorem unit {x : Cursor} (fresh : x.captures = [])
    (hit : compile fold (.seq (.one c) (tail body opt)) x some = some z) :
    After ⟨x,z⟩ := by
  rw [compile,compile,sequence,character] at hit
  split at hit
  · cases hit
  next u rest found =>
    split at hit
    · exact ⟨x.advance rest,one_unit found,(ended (x := x.advance rest) fresh hit).exact⟩
    · cases hit

theorem attempt {p : Code} (layout : Layout p) (one : p.captures ≠ 0)
    (hit : p.attempt i s = some z) : After ⟨initial i s,z⟩ := by
  change compile p.fold p.pattern (initial i s) some = some z at hit
  cases layout with
  | none zero => exact False.elim (one zero)
  | single _ shape =>
    rw [shape] at hit
    exact ⟨_,Before.refl _,(ended rfl hit).exact⟩
  | afterUnit _ shape =>
    rw [shape] at hit
    exact unit rfl hit

theorem scanned {p : Code} (layout : Layout p) (one : p.captures ≠ 0)
    (yes : Scanned p i s (some a)) : After a := by
  generalize eq : some a = result at yes
  induction yes with
  | found hit => cases eq;exact attempt layout one hit
  | retry _ _ _ ih => exact ih eq
  | exhausted | blocked => cases eq

end JsProof.Objects.RegExpTerminal
