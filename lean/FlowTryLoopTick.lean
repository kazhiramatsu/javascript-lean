import FlowTryFlowRun
import FlowClassicForBudget
import Test262TryLoopTrace

/-!
A loop action keeps the pending completion separate from its store.
The initial do-while test may be omitted. Continuing iterations always
test again. A break or throw exits before the update is evaluated.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryLoopComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open TryFlowComposition (Block Implements)
open TryLoop (Loop Next carry discharge)
variable {S V : Type} {s t : S} {r : TryFlow.Result V} {pre : Bool} {v : V} {n fuel : Nat}

structure Actions (S V : Type) where
  test : Code S Bool
  body : Block S V
  update : Code S Unit

structure Models (a : Actions S V) (m : Loop S V) : Prop where
  test : ∀ s, effect a.test s = (m.test s).map fun b => (b,s)
  body : Implements a.body m.body
  update : ∀ s, store a.update s = m.update s

abbrev Choice (V : Type) := Sum (TryFlow.Result V) (Bool × V)

def encode : Next S V → Choice V × S
  | .done (out,s) => (.inl out,s)
  | .more next t => (.inr (true,next),t)

def condition (a : Actions S V) (pre : Bool) : Code S Bool :=
  if pre then a.test else .done true

def tick (a : Actions S V) (input : Bool × V) : Code S (Choice V) :=
  (condition a input.1).bind fun enter =>
    if enter then
      a.body.bind fun result =>
        match carry input.2 result with
        | none => .done (.inl (discharge input.2 result))
        | some next => a.update.bind fun _ => .done (.inr (true,next))
    else .done (.inl (.normal (some input.2)))

variable {a : Actions S V} {m : Loop S V} {q : Next S V}

theorem condition_eq (h : Models a m) (pre s) :
    effect (condition a pre) s = (m.condition pre s).map fun b => (b,s) := by
  cases pre with
  | false => rfl
  | true => exact h.test s

theorem tick_eq (h : Models a m) (pre v s) :
    effect (tick a (pre,v)) s = (m.step pre v s).map encode := by
  rw [tick,sequence,condition_eq h,Loop.step]
  dsimp only
  cases m.condition pre s with
  | none => rfl
  | some enter =>
    cases enter with
    | false => rfl
    | true =>
      dsimp only [Option.map,Option.bind,Bind.bind]
      rw [ite_eq_left (rfl : true = true),ite_eq_left (rfl : true = true),sequence,h.body s]
      cases m.body s with
      | none => rfl
      | some p =>
        obtain ⟨r,t⟩ := p
        dsimp only [Option.bind,Bind.bind]
        cases carry v r with
        | none => rfl
        | some next =>
          rw [resume,h.update t]
          cases m.update t <;> rfl

theorem encode_injective {p q : Next S V} (same : encode p = encode q) : p = q := by
  cases p <;> cases q <;> simp [encode] at same
  · exact congrArg Next.done (Prod.ext same.1 same.2)
  · obtain ⟨rfl,rfl⟩ := same; rfl

theorem tick_iff (h : Models a m) :
    Trace (tick a (pre,v)) s (encode q).1 (encode q).2 ↔ TryLoop.Step m pre v s q := by
  rw [Trace,trace_iff,tick_eq h,← TryLoop.step_iff]
  change _ = some (encode q) ↔ _
  cases m.step pre v s with
  | none => constructor <;> intro eq <;> cases eq
  | some p =>
    rw [Option.map_some,Option.some.injEq,Option.some.injEq]
    exact ⟨encode_injective,congrArg encode⟩

end JsProof.Test262.TryLoopComposition
