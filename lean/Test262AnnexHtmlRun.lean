import Test262AnnexHtmlText

/-!
CreateHTML, B.2.2.2.1. Conversions in this fragment see either
a primitive or an ordinary object whose own toString throws a fresh
Test262Error. The only observable effect of that call is the exception.
Keep the stage of a failure in the trace even when both hooks throw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1500000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexHtml
open Values (Text)

inductive Input where
  | undef | null | str (u : Text) | number (n : Nat) | hook
  deriving Lean.ToExpr

inductive Fault where
  | type | test
  deriving Lean.ToExpr, DecidableEq

inductive Outcome where
  | normal (s : Text)
  | abrupt (e : Fault)
  deriving Lean.ToExpr, DecidableEq

inductive Event where
  | requireThis | stringifyThis | stringifyValue
  deriving DecidableEq

structure ResultTrace where
  events : List Event
  result : Outcome
  deriving DecidableEq

def coercible : Input → Bool
  | .undef | .null => false
  | _ => true

def stringOf : Input → Option Outcome
  | .undef => some (.normal (ascii "undefined"))
  | .null => some (.normal (ascii "null"))
  | .str s => some (.normal s)
  | .number n => do
      guard (n ≤ 9007199254740991)
      return .normal (← NumberText.render (.ofNat n))
  | .hook => some (.abrupt .test)

def fits (s : Text) := s.all (· < 65536) && decide (s.length ≤ 9007199254740991)

theorem fits_iff {s : Text} : fits s = true ↔ Text.Representable s := by
  have valid (xs : Text) : (xs.all (· < 65536)) = true ↔ Text.Valid xs := by
    induction xs with
    | nil => exact ⟨fun _ u mem => (by cases mem),fun _ => rfl⟩
    | cons x xs ih =>
      rw [List.all_cons,Bool.and_eq_true,ih]
      constructor
      · rintro ⟨h,v⟩ y hy
        rcases List.mem_cons.mp hy with rfl | mem
        · exact of_decide_eq_true h
        · exact v y mem
      · intro v
        exact ⟨decide_eq_true (v _ (.head _)),fun y mem => v _ (.tail _ mem)⟩
  rw [fits,Bool.and_eq_true,valid,decide_eq_true_iff]
  rfl

def required := [Event.requireThis]
def first := required ++ [.stringifyThis]
def both := first ++ [.stringifyValue]

def complete (events : List Event) (s : Text) : Option ResultTrace :=
  if fits s then some ⟨events,.normal s⟩ else none

def run (m : Method) (receiver value : Input) : Option ResultTrace :=
  if !coercible receiver then some ⟨required,.abrupt .type⟩ else
  match stringOf receiver with
  | none => none
  | some (.abrupt e) => some ⟨first,.abrupt e⟩
  | some (.normal s) =>
    match m.fieldName with
    | none => complete first (markup m.tag s none)
    | some name =>
      match stringOf value with
      | none => none
      | some (.abrupt e) => some ⟨both,.abrupt e⟩
      | some (.normal t) => complete both (markup m.tag s (some (name,escape t)))

inductive Created (m : Method) (receiver value : Input) : ResultTrace → Prop where
  | rejected : coercible receiver = false → Created m receiver value ⟨required,.abrupt .type⟩
  | receiverError : coercible receiver = true → stringOf receiver = some (.abrupt e) →
      Created m receiver value ⟨first,.abrupt e⟩
  | plain : coercible receiver = true → stringOf receiver = some (.normal s) →
      m.fieldName = none → Text.Representable (markup m.tag s none) →
      Created m receiver value ⟨first,.normal (markup m.tag s none)⟩
  | valueError : coercible receiver = true → stringOf receiver = some (.normal s) →
      m.fieldName = some name → stringOf value = some (.abrupt e) →
      Created m receiver value ⟨both,.abrupt e⟩
  | field : coercible receiver = true → stringOf receiver = some (.normal s) →
      m.fieldName = some name → stringOf value = some (.normal t) → Escaped t escaped →
      Text.Representable (markup m.tag s (some (name,escaped))) →
      Created m receiver value ⟨both,.normal (markup m.tag s (some (name,escaped)))⟩

theorem complete_iff {es s out} : complete es s = some out ↔
    Text.Representable s ∧ out = ⟨es,.normal s⟩ := by
  unfold complete
  split
  next h => simp [fits_iff.mp h,eq_comm]
  next h => simp [mt fits_iff.mpr h]

theorem run_iff {m r v out} : run m r v = some out ↔ Created m r v out := by
  constructor
  · intro h
    cases a : coercible r with
    | false => simp [run,a] at h; cases h; exact .rejected a
    | true =>
      cases b : stringOf r with
      | none => simp [run,a,b] at h
      | some x =>
        cases x with
        | abrupt e => simp [run,a,b] at h; cases h; exact .receiverError a b
        | normal s =>
          cases c : m.fieldName with
          | none =>
            simp [run,a,b,c,complete_iff] at h
            obtain ⟨ok,rfl⟩ := h
            exact .plain a b c ok
          | some name =>
            cases d : stringOf v with
            | none => simp [run,a,b,c,d] at h
            | some y =>
              cases y with
              | abrupt e => simp [run,a,b,c,d] at h; cases h; exact .valueError a b c d
              | normal t =>
                simp [run,a,b,c,d,complete_iff] at h
                obtain ⟨ok,rfl⟩ := h
                exact .field a b c d (escaped_iff.mpr rfl) ok
  · intro h
    cases h with
    | rejected a => simp [run,a]
    | receiverError a b => simp [run,a,b]
    | plain a b c ok => simp [run,a,b,c,complete_iff,ok]
    | valueError a b c d => simp [run,a,b,c,d]
    | field a b c d e ok =>
      cases escaped_iff.mp e
      simp [run,a,b,c,d,complete_iff,ok]

theorem deterministic {m r v x y} (a : Created m r v x) (b : Created m r v y) : x = y :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

theorem skipped {m : Method} (h : m.fieldName = none) (r v w : Input) :
    run m r v = run m r w := by
  cases c : stringOf r with
  | none => simp [run,c]
  | some t => cases t <;> simp [run,c,h]

theorem receiver_first (m : Method) (v : Input) :
    run m .hook v = some ⟨first,.abrupt .test⟩ := by rfl

end JsProof.Test262.AnnexHtml
