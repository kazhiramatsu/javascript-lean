import Test262JumpCatchBody

/-!
FOR is the only surrounding label. A catch may continue the same loop, break out through LabelledEvaluation, or perform an unlabelled break. Return bypasses catch and loop.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpCatch
open TryLoop (Trace Step)
open GeneratorMeta (V num)

def machine (p : Program) (labels : List String) : TryLoop.Loop State V where
  test := fun _ => some true
  body := TryLoop.adapt labels (iteration p)
  update := some

def caught (p : Program) (s : State) := record (bump s) (num p.payload)

def stopped (p : Program) :=
  TryLoop.discharge (.undef : V) (.stop p.target (some .undef))

theorem one_return {p s} (small : p.limit ≤ 2^53) (last : s.x+1 = p.limit) :
    Trace (machine p ["FOR"]) 1 true .undef s (.returned .undef,bump s) := by
  exact .done (Step.exit (m := machine p ["FOR"]) (e := .returned .undef) (v := .undef) rfl (TryLoop.routed (terminal small last)) rfl)

theorem one_break {p s} (small : p.limit ≤ 2^53) (early : s.x+1 < p.limit)
    (stop : p.continuing = false) :
    Trace (machine p ["FOR"]) 1 true .undef s (stopped p,caught p s) := by
  have first := TryLoop.routed (ls := ["FOR"]) (intercepted small early)
  rw [transfer,stop] at first
  exact .done (.exit rfl first rfl)

theorem one_continue {p s} (small : p.limit ≤ 2^53) (early : s.x+1 < p.limit)
    (next : p.continuing = true) :
    Step (machine p ["FOR"]) true .undef s (.more .undef (caught p s)) := by
  have first := TryLoop.routed (ls := ["FOR"]) (intercepted small early)
  rw [transfer,next,Program.target] at first
  cases named : p.targeted <;> rw [named] at first <;> exact .more rfl first rfl rfl

theorem close_break (p : Program) :
    TryFlow.ClosedLabel "FOR" (stopped p) (.normal (some .undef)) := by
  unfold stopped Program.target
  cases p.targeted
  · exact .normal
  · exact .accepted

end JsProof.Test262.JumpCatch
