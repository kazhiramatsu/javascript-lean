import FlowClassCommandAfter
import FlowClassInspectThen
import FlowClassEvents

/-! Bind both the returned value and the current heap when the evaluator
    exposes the pair directly. This also applies to abrupt completions. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.Linear.Gate
open Commands (receipt)

variable {W A B : Type} {w : W} {x : Code W A} {f : Option (A × W)}

theorem receiving {k : A → Code W B} {g : A × W → Option (B × W)}
    (head : effect x w = f)
    (tail : ∀ a s, effect (k a) s = g (a,s)) :
    effect (x.bind k) w = (f >>= g) := by
  rw [sequence,head]
  cases f with
  | none => rfl
  | some p => cases p; exact tail _ _

theorem allowed {ok : Bool} (tail : ok = true → effect x w = f) :
    effect (insist ok x) w = (do guard ok; f) := by
  cases ok with
  | false => rfl
  | true => exact tail rfl

theorem changed {k : Unit → Code W A} {d : Code W Unit} {u : Option W}
    {g : W → Option (A × W)} (head : effect d w = u.map receipt)
    (tail : ∀ s, effect (k ()) s = g s) :
    effect (d.bind k) w = (u >>= g) := by
  rw [sequence,head]
  cases u with
  | none => rfl
  | some s => exact tail s

theorem collected {C : Type} {step : C → Code W A} {read : W → C → Option (A × W)}
    {run : W → List C → Option (List A × W)}
    (one : ∀ a s, effect (step a) s = read s a)
    (nil : ∀ s, run s [] = some ([],s))
    (cons : ∀ s a rest, run s (a::rest) = do
      let (x,u) ← read s a
      let (xs,t) ← run u rest
      return (x::xs,t)) (items : List C) (s : W) :
    effect (Events.compile step items) s = run s items := by
  induction items generalizing s with
  | nil => rw [nil]; rfl
  | cons a rest ih =>
    rw [Events.compile,cons]
    apply receiving (one a s)
    intro value u
    apply receiving (ih u)
    intro xs t
    rfl

end JsProof.Flow.Linear.Gate
