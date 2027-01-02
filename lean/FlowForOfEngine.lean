import FlowForOfCleanup
import FlowClassicForBudget
import Test262ForOfEffects

/-!
One VM step pulls once. Only an item enters the binding and body. An
exhausted iterator and a failed pull bypass return lookup. A matching
continue carries a value to the next pull. Every other body completion
is filled before IteratorClose, whose action keeps the mutated state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfComposition
open Flow.Linear
open AnnexEvalComposition (Trace)
open ForOf (Exit Fault ReturnMethod ReturnResult Cleanup)
variable {S : Type} {s t : S}
open ForOf (Engine Pull Cause Progress Final Scalar)
open Flow.LinearRecurrence (Decision Path resume)
abbrev Result := Cause × Exit
abbrev Head := Decision Result Scalar


structure Actions (S : Type) where
  pull : Code S Pull
  body : Scalar → Code S Exit
  cleanup : Closing S

structure Models (a : Actions S) (m : Engine S) : Prop where
  pull : ∀ s, effect a.pull s = some (m.pull s)
  body : ∀ v s, effect (a.body v) s = some (m.body v s)
  cleanup : Implements a.cleanup m.cleanup

def pack : Progress S → Head × S
  | .halt r => (.inl (r.why,r.exit),r.state)
  | .more v s => (.inr v,s)

def unpack : Head → S → Progress S
  | .inl (why,exit),s => .halt ⟨why,exit,s⟩
  | .inr v,s => .more v s

theorem unpack_pack (p : Progress S) : unpack (pack p).1 (pack p).2 = p := by
  cases p <;> rfl

theorem pack_unpack (q : Head) (s : S) : pack (unpack q s) = (q,s) := by
  cases q <;> rfl

def after (a : Actions S) (labels : List String) (v : Scalar) (exit : Exit) : Code S Head :=
  if exit.continues labels then .done (.inr (exit.carried v)) else
    let pending := exit.fill (some v)
    (close a.cleanup pending).bind fun result => .done (.inl (.closed pending,result))

def step (a : Actions S) (labels : List String) (v : Scalar) : Code S Head :=
  a.pull.bind fun
    | .done => .done (.inl (.exhausted,.normal (some v)))
    | .failed err => .done (.inl (.protocol err,.raised err))
    | .item value => (a.body value).bind (after a labels v)

variable {a : Actions S} {m : Engine S} {labels : List String} {v : Scalar} {q : Head}

theorem after_eq (model : Models a m) (labels : List String) (v : Scalar) (e : Exit) (s : S) :
    effect (after a labels v e) s = some (pack (m.after labels v e s)) := by
  rw [after,Engine.after]
  cases e.continues labels with
  | true => rfl
  | false =>
    rw [ite_eq_right Bool.false_ne_true,sequence,close_eq model.cleanup]
    rfl

theorem step_eq (model : Models a m) (labels : List String) (v : Scalar) (s : S) :
    effect (step a labels v) s = some (pack (m.step labels v s)) := by
  rw [step,sequence,model.pull,Engine.step]
  obtain ⟨out,t⟩ := m.pull s
  cases out with
  | done | failed => rfl
  | item value =>
    dsimp only [Bind.bind,Option.bind]
    rw [sequence,model.body]
    dsimp only [Bind.bind,Option.bind]
    rw [after_eq model]

theorem step_iff (model : Models a m) :
    Trace (step a labels v) s q t ↔ m.step labels v s = unpack q t := by
  rw [Trace,trace_iff,step_eq model,Option.some.injEq]
  constructor
  · intro hit
    exact (unpack_pack _).symm.trans (congrArg (fun p => unpack p.1 p.2) hit)
  · intro hit; rw [hit,pack_unpack]

end JsProof.Test262.ForOfComposition
