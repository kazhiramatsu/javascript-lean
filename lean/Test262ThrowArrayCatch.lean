import Test262ThrowArrayWindow
import Test262ThrowArrayConcat

/-!
The throw operand is evaluated before the handler runs. All loops read from the exact object carried by that throw and the post-operand heap. A failed operand lookup, construction, comparison or range prevents a successful execution.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThrowArray
open GeneratorMeta (unpack repack)

structure Trial where
  expr : Expression
  first : Window
  rest : List Window
  deriving Lean.ToExpr

def Trial.body (r : Trial) (n : Names) : TryFlow.Action State Objects.Value := fun s => do
  let (i,h) ← eval n s.heap r.expr
  pure (.thrown (.object i),{s with heap := h})

def Trial.handler (r : Trial) (n : Names) : TryFlow.Handler State Objects.Value
  | .object i,s => do
    let t ← ranges i n (r.first :: r.rest) s
    pure (.normal (some .undef),t)
  | _,_ => none

def Trial.run (r : Trial) (n : Names) (s : State) : Option State := do
  let (.normal _,t) ← TryFlow.run .undef (r.body n) (some (r.handler n)) none s | none
  pure t

def Trial.Proved (r : Trial) (n : Names) (s t : State) :=
  ∃ i h, Evaluated n s.heap r.expr i h ∧
    Windows i n (r.first :: r.rest) {s with heap := h} t

theorem trial_iff {r : Trial} {n s t} : r.run n s = some t ↔ r.Proved n s t := by
  constructor
  · intro ok
    obtain ⟨⟨status,w⟩,ran,ok⟩ := unpack ok
    obtain ⟨_,_,operand,_⟩ := TryFlow.run_iff.mp ran
    obtain ⟨⟨i,h⟩,made,_⟩ := unpack operand
    have step : r.body n s = some (.thrown (.object i),{s with heap := h}) := repack made rfl
    have run := TryFlow.run_iff.mp ran
    obtain ⟨y,hit,out⟩ := (TryFlow.caught_iff step).mp run
    rw [Trial.handler] at hit
    obtain ⟨u,steps,eq⟩ := unpack hit
    cases eq
    cases out
    cases ok
    exact ⟨i,h,eval_iff.mp made,ranges_iff.mp steps⟩
  · rintro ⟨i,h,made,steps⟩
    have step : r.body n s = some (.thrown (.object i),{s with heap := h}) :=
      repack (eval_iff.mpr made) rfl
    have act : r.handler n (.object i) {s with heap := h} = some (.normal (some .undef),t) :=
      repack (ranges_iff.mpr steps) rfl
    have ran := TryFlow.caught (u := Objects.Value.undef) (k := r.handler n) step act
    exact repack (TryFlow.run_iff.mpr ran) rfl

theorem Trial.Proved.execution {r : Trial} {n s t} (ok : r.Proved n s t) :
    TryFlow.Execution .undef (r.body n) (some (r.handler n)) none s
      (.normal (some .undef),t) := by
  obtain ⟨i,h,made,steps⟩ := ok
  have step : r.body n s = some (.thrown (.object i),{s with heap := h}) :=
    repack (eval_iff.mpr made) rfl
  have act : r.handler n (.object i) {s with heap := h} = some (.normal (some .undef),t) :=
    repack (ranges_iff.mpr steps) rfl
  exact TryFlow.caught (k := r.handler n) step act

end JsProof.Test262.ThrowArray
