import Test262AnnexCallTargetExecute

/-! Assertions observe the program's state after the ReferenceError
has been caught. The contextual name case chains any positive number
of independent calls in the same Script. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
namespace JsProof.Test262.AnnexCallTarget
open Objects.WebCallTarget

inductive Cell where
  | called | converted | right
  deriving Lean.ToExpr

def read (s : Flags) : Cell → Bool
  | .called => s.called
  | .converted => s.converted
  | .right => s.right

structure Claim where
  cell : Cell
  expected : Bool
  deriving Lean.ToExpr

def claims (s : Flags) : List Claim → Bool
  | [] => true
  | c :: cs => decide (read s c.cell = c.expected) && claims s cs

inductive Observes (s : Flags) : List Claim → Prop where
  | nil : Observes s []
  | cons : read s c.cell = c.expected → Observes s rest → Observes s (c :: rest)

theorem claims_iff {s cs} : claims s cs = true ↔ Observes s cs := by
  constructor
  · intro ok
    induction cs with
    | nil => exact .nil
    | cons c cs ih =>
      rw [claims,Bool.and_eq_true,decide_eq_true_eq] at ok
      exact .cons ok.1 (ih ok.2)
  · intro ok
    induction ok with
    | nil => rfl
    | cons claim _ ih => rw [claims,decide_eq_true claim,ih];rfl

inductive Program where
  | hooks (a : Action) (cs : List Claim)
  | contextual (a : Action) (rest : List Action)
  deriving Lean.ToExpr

def many (s : Flags) : List Action → Bool
  | [] => true
  | a :: rest =>
    match attempt .asyncName a s with
    | some t => many t rest
    | none => false

inductive Sequence : Flags → List Action → Prop where
  | nil : Sequence s []
  | cons : Caught .asyncName a s t → Sequence t rest → Sequence s (a :: rest)

theorem many_iff {s xs} : many s xs = true ↔ Sequence s xs := by
  constructor
  · intro h
    induction xs generalizing s with
    | nil => exact .nil
    | cons a rest ih =>
      rw [many] at h
      split at h
      next result ok => exact .cons (caught.mp ok) (ih h)
      next => cases h
  · intro h
    induction h with
    | nil => rfl
    | cons call _ ih => rw [many,caught.mpr call];exact ih

def check : Program → Bool
  | .hooks a cs =>
    match attempt .object a {} with
    | some t => claims t cs
    | none => false
  | .contextual a rest => many {} (a :: rest)

inductive Verified : Program → Prop where
  | hooks : Caught .object a {} t → Observes t cs → Verified (.hooks a cs)
  | contextual : Sequence {} (a :: rest) → Verified (.contextual a rest)

theorem check_iff {p} : check p = true ↔ Verified p := by
  constructor
  · intro ok
    cases p with
    | hooks a cs =>
      rw [check] at ok
      split at ok
      next t call => exact .hooks (caught.mp call) (claims_iff.mp ok)
      next => cases ok
    | contextual => exact .contextual (many_iff.mp ok)
  · intro ok
    cases ok with
    | hooks call obs => rw [check,caught.mpr call];exact claims_iff.mpr obs
    | contextual calls => exact many_iff.mpr calls

end JsProof.Test262.AnnexCallTarget
