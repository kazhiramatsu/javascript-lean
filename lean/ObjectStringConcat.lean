import ObjectStringBuild

/-! Each appended substring is produced by one ToString call in
the previous call's final state. The event list records the original
arguments in order, even for repeated references to the same object. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Build
open Values (Text)

inductive Appends (ops : Ops S) (budget : Nat) :
    Heap S → Text → List Value → Text → Heap S → List Event → Prop where
  | empty : Appends ops budget h s [] s h []
  | next : toText ops h x = some (.normal piece,t) → Fits budget (s.length + piece.length) →
      Appends ops budget t (s ++ piece) rest result u events →
      Appends ops budget h s (x :: rest) result u (.text x (.normal piece) :: events)

variable {S : Type} {ops : Ops S} {h t u : Heap S} {budget : Nat} {s result : Text}
    {args : List Value} {events : List Event} {x e : Value}

theorem concat_iff :
    (concat budget s args).run ops h = some ⟨.value result,u,events⟩ ↔
      Appends ops budget h s args result u events := by
  constructor
  · intro ok
    induction args generalizing h s events with
    | nil => cases ok;exact .empty
    | cons x xs ih =>
      rw [concat] at ok
      obtain ⟨piece,t,more,converted,rest,rfl⟩ := step_iff.mp ok
      split at rest
      next fits => exact .next converted fits (ih rest)
      next => cases rest
  · intro ok
    induction ok with
    | empty => rfl
    | next step fits _ ih =>
      rw [concat]
      apply step_iff.mpr
      exact ⟨_,_,_,step,by rw [ite_eq_left fits];exact ih,rfl⟩

theorem Appends.representable (ok : Appends ops budget h s args result u events)
    (valid : Text.Representable s) : Text.Representable result := by
  induction ok with
  | empty => exact valid
  | next next fits _ ih =>
    apply ih
    exact ⟨Text.valid_append.mpr ⟨valid.1,(Strings.representable next).1⟩,
      by rw [List.length_append];exact Nat.le_trans fits (Nat.min_le_right ..)⟩

theorem Appends.count (ok : Appends ops budget h s args result u events) :
    events.length = args.length := by
  induction ok with
  | empty => rfl
  | next _ _ _ ih => exact congrArg Nat.succ ih

theorem concat_throws (budget : Nat) (s : Text) (tail : List Value)
    (bad : toText ops h x = some (.throwValue e,t)) :
    (concat budget s (x :: tail)).run ops h =
      some ⟨.throwValue e,t,[.text x (.throwValue e)]⟩ := by
  rw [concat]
  exact (Execution.thrown (r:=.text x) (coerce_iff.mp bad)).run

theorem concat_next {piece : Text} {out : Report S}
    (good : toText ops h x = some (.normal piece,t))
    (fits : Fits budget (s.length + piece.length))
    (tail : (concat budget (s ++ piece) args).run ops t = some out) :
    (concat budget s (x :: args)).run ops h =
      some (out.prepend (.text x (.normal piece))) := by
  rw [concat,Recipe.run,Request.invoke,good]
  dsimp only
  rw [ite_eq_left fits,tail]
  rfl

end JsProof.Objects.Strings.Build
