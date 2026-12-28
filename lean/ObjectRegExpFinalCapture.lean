import ObjectRegExpIndices

/-! ECMA-262 (2025) §22.2.2.7. A terminal capture calls its
continuation with the matched substring installed at slot 1.
An optional terminal capture may instead leave the slot absent.
The result retains the actual entry and exit cursors. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpTerminal
open RegExpCore
open Values (Text)

inductive Ended (x : Cursor) : Cursor → Prop where
  | missed : x.slot 1 = none → Ended x x
  | captured : Before x y → Ended x (x.store 1 y)

def tail (p : Pattern) (optional : Bool) :=
  if optional then Pattern.times 0 (some 1) true (.group 1 p) else .group 1 p

theorem present (hit : compile fold (.group 1 p) x some = some z) : Ended x z := by
  change compile fold p x (fun y => some (x.store 1 y)) = _ at hit
  obtain ⟨y,prior,seen⟩ := (compiled fold p).success _ _ _ hit
  cases seen
  exact .captured prior

theorem possible {x : Cursor} {p : Pattern} (noneYet : x.captures = [])
    (hit : compile fold (.times 0 (some 1) true (.group 1 p)) x some = some z) :
    Ended x z := by
  let q := Pattern.group 1 p
  let r := Repeat.mk (compile fold q) q.slots true
  have fwd : Forward r.body := compiled fold q
  have clean : x.clear q.slots = x := by
    obtain ⟨a,b,c⟩ := x
    change c = [] at noneYet
    subst c
    rfl
  change r.run 0 (some 1) x some = some z at hit
  rw [r.greedy_branch fwd (by decide) rfl] at hit
  cases first : r.step r.run 0 (some 1) x some with
  | none =>
    rw [first] at hit
    change some x = some z at hit
    cases hit
    exact .missed (by rw [Cursor.slot,noneYet];rfl)
  | some a =>
    rw [first] at hit
    change some a = some z at hit
    cases hit
    change compile fold p (x.clear q.slots) (fun y =>
      if 0 = 0 ∧ ((x.clear q.slots).store 1 y).index = x.index then none
      else r.run 0 (some 0) ((x.clear q.slots).store 1 y) some) = some z at first
    rw [clean] at first
    obtain ⟨y,prior,seen⟩ := (compiled fold p).success _ _ _ first
    split at seen
    · cases seen
    · rw [r.equation fwd] at seen
      change some (x.store 1 y) = some z at seen
      cases seen
      exact .captured prior

theorem ended {x : Cursor} {optional : Bool} (noneYet : x.captures = [])
    (hit : compile fold (tail p optional) x some = some z) : Ended x z := by
  cases optional with
  | false => exact present hit
  | true => exact possible noneYet hit

end JsProof.Objects.RegExpTerminal
