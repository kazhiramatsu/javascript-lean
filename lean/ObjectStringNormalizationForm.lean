import ObjectStringRequire

/-! ECMA-262 (2025) §22.1.3.15 steps 3–5. The default applies
only to undefined. Other arguments undergo ToString before the
case-sensitive check against the four normalization-form names. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Entrance
open Values (Text)

inductive Form where
  | nfc | nfd | nfkc | nfkd
  deriving Repr, Lean.ToExpr, DecidableEq

def Form.units : Form → Text
  | .nfc => [78,70,67]
  | .nfd => [78,70,68]
  | .nfkc => [78,70,75,67]
  | .nfkd => [78,70,75,68]

def form (s : Text) : Option Form :=
  if s = Form.nfc.units then some .nfc else
  if s = Form.nfd.units then some .nfd else
  if s = Form.nfkc.units then some .nfkc else
  if s = Form.nfkd.units then some .nfkd else none

theorem recognized : form s = some f ↔ s = f.units := by
  constructor
  · intro ok
    unfold form at ok
    split at ok
    next eq => cases ok; exact eq
    split at ok
    next eq => cases ok; exact eq
    split at ok
    next eq => cases ok; exact eq
    split at ok
    next eq => cases ok; exact eq
    next => cases ok
  · intro eq
    rw [eq]
    cases f <;> rfl

theorem rejected : form s = none ↔ ∀ f : Form, s ≠ f.units := by
  constructor
  · intro bad f eq
    rw [recognized.mpr eq] at bad
    cases bad
  · intro invalid
    cases hit : form s with
    | none => rfl
    | some f => exact False.elim (invalid f (recognized.mp hit))

inductive Failure where
  | typeError
  | rangeError
  | thrown (v : Value)
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Result where
  | ready (subject : Text) (form : Option Form)
  | stop (failure : Failure)
  deriving Repr, Lean.ToExpr, DecidableEq

variable {S : Type} {h t : Heap S} {ops : Ops S} {s : Text} {v : Value} {out : Result}

def finish (s : Text) : Completion Text → Result
  | .normal w => match form w with
    | none => .stop .rangeError
    | some f => .ready s (some f)
  | .throwValue e => .stop (.thrown e)
  | .typeError => .stop .typeError

def second (ops : Ops S) (h : Heap S) (s : Text) : Option Value → Option (Result × Heap S)
  | none => some (.ready s none,h)
  | some arg =>
    if arg = .undef then some (.ready s (some .nfc),h)
    else do
      let (completion,t) ← toText ops h arg
      return (finish s completion,t)

inductive Second (ops : Ops S) (h : Heap S) (s : Text) :
    Option Value → Result → Heap S → Prop where
  | plain : Second ops h s none (.ready s none) h
  | default : Second ops h s (some .undef) (.ready s (some .nfc)) h
  | present {v : Value} {completion : Completion Text} {t : Heap S} : v ≠ .undef → Coerced ops h v .string ops.codec.asText (completion,t) →
      Second ops h s (some v) (finish s completion) t

theorem second_iff :
    second ops h s arg = some (out,t) ↔ Second ops h s arg out t := by
  constructor
  · intro ok
    cases arg with
    | none => cases ok;exact .plain
    | some a =>
      rw [second] at ok
      split at ok
      next eq => cases ok;cases eq; exact .default
      next ne =>
        obtain ⟨⟨c,u⟩,hit,done⟩ := Assign.bind_some_iff.mp ok
        cases done
        exact .present ne (coerce_iff.mp hit)
  · intro proof
    cases proof with
    | plain | default => rfl
    | present ne cast => rw [second,ite_eq_right ne,toText,coerce_iff.mpr cast];rfl

theorem Second.range (bad : Second ops h s arg (.stop .rangeError) t) :
    ∃ v w, arg = some v ∧ v ≠ .undef ∧
      Coerced ops h v .string ops.codec.asText (.normal w,t) ∧
      ∀ f : Form, w ≠ f.units := by
  generalize eq : Result.stop .rangeError = res at bad
  cases bad with
  | plain | default => cases eq
  | @present value c _ ne cast =>
    cases c with
    | typeError | throwValue => cases eq
    | normal w =>
      rw [finish] at eq
      split at eq
      next unknown => exact ⟨value,w,rfl,ne,cast,rejected.mp unknown⟩
      next => cases eq

end JsProof.Objects.Strings.Entrance
