import ObjectRules
import ObjectAssignPlan

/-! ECMA-262 (2025) §7.1.1.1, OrdinaryToPrimitive. A non-callable
property and a callable returning an object both advance to the next
method. The next lookup takes place in the resulting heap. The caller
is responsible for checking @@toPrimitive before entering this operation. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Conversion

inductive Hint where
  | number | string
  deriving DecidableEq, Repr, Lean.ToExpr

def valueOfKey : Key := .string [118,97,108,117,101,79,102]
def toStringKey : Key := .string [116,111,83,116,114,105,110,103]

def Hint.first : Hint → Key
  | .number => valueOfKey
  | .string => toStringKey

def Hint.second : Hint → Key
  | .number => toStringKey
  | .string => valueOfKey

structure Operations (S : Type) where
  get : Heap S → ObjectId → Key → Option (Outcome S Value)
  callable : Heap S → Value → Bool
  call : Heap S → Value → Value → List Value → Option (Outcome S Value)

variable {S : Type}

def candidate : Value → Option Value
  | .object _ => none
  | v => some v

def attempt (ops : Operations S) (h : Heap S) (i : ObjectId) (key : Key) :
    Option (Outcome S (Option Value)) :=
  (ops.get h i key).bind fun property =>
    Outcome.bind property fun method next =>
      if ops.callable next method then
        (ops.call next method (.object i) []).map (Outcome.map candidate)
      else some (.normal none,next)

def finish (out : Outcome S (Option Value)) : Outcome S Value :=
  match out.1 with
  | .typeError | .normal none => (.typeError,out.2)
  | .throwValue e => (.throwValue e,out.2)
  | .normal (some v) => (.normal v,out.2)

def ordinary (ops : Operations S) (h : Heap S) (i : ObjectId) (hint : Hint) :
    Option (Outcome S Value) :=
  (attempt ops h i hint.first).bind fun first =>
    match first.1 with
    | .normal none => (attempt ops first.2 i hint.second).map finish
    | _ => some (finish first)

inductive Attempts (ops : Operations S) (h : Heap S) (i : ObjectId) (k : Key) :
    Outcome S (Option Value) → Prop where
  | typeError : ops.get h i k = some (.typeError,t) → Attempts ops h i k (.typeError,t)
  | thrown : ops.get h i k = some (.throwValue e,t) → Attempts ops h i k (.throwValue e,t)
  | skipped : ops.get h i k = some (.normal v,t) → ops.callable t v = false →
      Attempts ops h i k (.normal none,t)
  | called : ops.get h i k = some (.normal v,t) → ops.callable t v = true →
      ops.call t v (.object i) [] = some out → Attempts ops h i k (out.map candidate)

inductive Ordinary (ops : Operations S) (h : Heap S) (i : ObjectId) (hint : Hint) :
    Outcome S Value → Prop where
  | typeError : Attempts ops h i hint.first (.typeError,t) → Ordinary ops h i hint (.typeError,t)
  | thrown : Attempts ops h i hint.first (.throwValue e,t) → Ordinary ops h i hint (.throwValue e,t)
  | immediate : Attempts ops h i hint.first (.normal (some v),t) →
      Ordinary ops h i hint (.normal v,t)
  | fallback : Attempts ops h i hint.first (.normal none,t) →
      Attempts ops t i hint.second second → Ordinary ops h i hint (finish second)

variable {ops : Operations S} {h t : Heap S} {i : ObjectId} {k : Key} {hint : Hint}
  {result : Outcome S (Option Value)} {out : Outcome S Value}

theorem Attempts.run (step : Attempts ops h i k result) : attempt ops h i k = some result := by
  cases step with
  | typeError get | thrown get => rw [attempt,get]; rfl
  | skipped get notCallable =>
    rw [attempt,get]
    dsimp only [Option.bind,Outcome.bind]
    rw [notCallable]
    rfl
  | called get callable called =>
    rw [attempt,get]
    dsimp only [Option.bind,Outcome.bind]
    rw [ite_eq_left callable,called]
    rfl

theorem attempt_iff : attempt ops h i k = some result ↔ Attempts ops h i k result := by
  refine ⟨?_,Attempts.run⟩
  intro ok
  obtain ⟨⟨c,next⟩,get,rest⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | typeError => cases rest; exact .typeError get
  | throwValue => cases rest; exact .thrown get
  | normal v =>
    dsimp only [Outcome.bind] at rest
    split at rest
    · next callable =>
      obtain ⟨out,called,rfl⟩ := Assign.map_some rest
      exact .called get callable called
    · next skipped =>
      cases rest
      exact .skipped get (Bool.eq_false_iff.mpr skipped)

theorem Ordinary.run (steps : Ordinary ops h i hint out) : ordinary ops h i hint = some out := by
  cases steps with
  | typeError first | thrown first | immediate first => rw [ordinary,first.run]; rfl
  | fallback first second =>
    rw [ordinary,first.run]
    dsimp only [Option.bind]
    rw [second.run]
    rfl

theorem ordinary_iff : ordinary ops h i hint = some out ↔ Ordinary ops h i hint out := by
  refine ⟨?_,Ordinary.run⟩
  intro ok
  obtain ⟨⟨first,next⟩,task,rest⟩ := Assign.bind_some_iff.mp ok
  have tried := attempt_iff.mp task
  cases first with
  | typeError => cases rest; exact .typeError tried
  | throwValue => cases rest; exact .thrown tried
  | normal value =>
    cases value with
    | some v => cases rest; exact .immediate tried
    | none =>
      obtain ⟨second,ran,rfl⟩ := Assign.map_some rest
      exact .fallback tried (attempt_iff.mp ran)

theorem Ordinary.deterministic {other : Outcome S Value}
    (first : Ordinary ops h i hint out) (second : Ordinary ops h i hint other) :
    out = other := Option.some.inj (first.run.symm.trans second.run)

end JsProof.Objects.Conversion
