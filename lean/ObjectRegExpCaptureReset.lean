import ObjectRegExpContext
import ObjectRegExpLaws

/-! ECMA-262 RepeatMatcher clears exactly the capture slots in its
body. This happens before the next left alternative or reference is
tried. An unset capture references the empty string. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpContext
open RegExpCore (Cursor Matcher Continue Repeat Runner)
open Values (Text)

theorem reset_effect (p : Term) (x : Cursor) (i : Nat) :
    let y := x.clear p.slots
    y.rest = x.rest ∧ y.index = x.index ∧
    (p.slots.contains i = false → y.slot i = x.slot i) ∧
    (p.slots.contains i = true → y.slot i = none ∧ y.value i = .undef) := by
  dsimp only
  refine ⟨rfl,rfl,?_,?_⟩
  · intro outside
    rw [Cursor.cleared,outside]
    rfl
  · intro inside
    exact ⟨by rw [Cursor.cleared,ite_eq_left inside],Cursor.cleared_value _ inside⟩

theorem reset_reference (s : Text) (m : Modes) (x : Cursor) (p : Term) (i : Nat)
    (inside : p.slots.contains i = true) (k : Continue) :
    compile s m (.back i) (x.clear p.slots) k = k (x.clear p.slots) :=
  unset ((reset_effect p x i).2.2.2 inside).1 m.fold k

theorem repeat_forward_reference (s : Text) (m : Modes) (x : Cursor) (p : Term) (i : Nat)
    (inside : p.slots.contains i = true) (greedy : Bool) (next : Runner)
    (lo : Nat) (hi : Option Nat) (k : Continue) :
    let r := Repeat.mk (compile s m (.seq (.back i) p)) p.slots greedy
    r.step next lo hi x k = (Repeat.mk (compile s m p) p.slots greedy).step next lo hi x k := by
  change compile s m (.back i) (x.clear p.slots)
    (fun y => compile s m p y _) = _
  rw [reset_reference _ _ _ _ _ inside]
  rfl

end JsProof.Objects.RegExpContext
