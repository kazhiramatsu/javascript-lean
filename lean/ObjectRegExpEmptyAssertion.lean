import ObjectRegExpContextExec

/-! Empty lookahead is a zero-width match at every in-bounds
position. Its negative form never matches, even after a retry. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpContext.EmptyAssertion
open Values (Text Number)
open RegExpCore (initial Cursor Continue Hit)

def term (b : Bool) := Term.ahead b (.basic .empty)

theorem next (s : Text) (m : Modes) (x : Cursor) (k : Continue) :
    compile s m (term true) x k = k x ∧ compile s m (term false) x k = none :=
  ⟨rfl,rfl⟩

theorem failure (s : Text) (m : Modes) (b : Bool) (i : Nat) (tail : Text) :
    walk (compile s m (term false)) b i tail = none := by
  induction tail generalizing i with
  | nil => rfl
  | cons c cs ih =>
    rw [walk,(next _ _ _ _).2]
    cases b with
    | true => rfl
    | false => exact ih _

def point (i : Nat) (s : Text) : Hit := ⟨initial i (s.drop i),initial i (s.drop i)⟩

theorem result (p : Rule) (b : Bool) (body : p.body = term b) (v : Number) (s : Text) :
    p.search s v = if p.header.start v ≤ s.length ∧ b = true
      then some (point (p.header.start v) s) else none := by
  unfold Rule.search
  dsimp only
  split
  next inBounds =>
    cases b with
    | true =>
      rw [body,walk.eq_def,(next _ _ _ _).1,ite_eq_left (And.intro inBounds rfl)]
      rfl
    | false =>
      rw [body,failure,ite_eq_right (show ¬(p.header.start v ≤ s.length ∧ false = true) from
        fun bad => Bool.false_ne_true bad.2)]
  next past => rw [ite_eq_right (show ¬(p.header.start v ≤ s.length ∧ b = true) from
    fun h => past h.1)]

end JsProof.Objects.RegExpContext.EmptyAssertion
