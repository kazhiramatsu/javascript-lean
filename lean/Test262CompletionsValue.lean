import Test262Assert
import Test262ObjectValues

/-!
Edition 16 Completion Records for the statement fragment. The internal
empty slot is none. JavaScript undefined is a genuine payload. Labels
remain part of the completion until their owning construct handles them.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Completions
open Values

/-- The admitted numeric syntax contains exact non-negative integers
only. Intermediate arithmetic is confined to small loop counters. -/
inductive Scalar where
  | undef | null | bool (b : Bool) | num (n : Nat) | text (s : Text)
  deriving DecidableEq, Lean.ToExpr

def Scalar.datum : Scalar → Datum
  | .undef => .undef
  | .null => .null
  | .bool b => .flag b
  | .num n => .number (.ofNat n)
  | .text s => .text s

def Scalar.test (v : Scalar) : Bool := v.datum.truth

inductive Exit where
  | normal | thrown
  | stop (target : Option String)
  | next (target : Option String)
  deriving DecidableEq, Lean.ToExpr

structure Completion where
  kind : Exit
  value : Option Scalar
  deriving DecidableEq, Lean.ToExpr

def empty : Completion := ⟨.normal,none⟩
def returned (v : Scalar) : Completion := ⟨.normal,some v⟩
def undefined : Completion := returned .undef

/-- UpdateEmpty. Neither the exit kind nor its target is changed. -/
def Completion.fill (x : Completion) (prior : Option Scalar) : Completion :=
  match x.value with
  | none => ⟨x.kind,prior⟩
  | some _ => x

def Completion.asValue (x : Completion) := x.value.getD .undef

def Completion.withUndefined (x : Completion) := x.fill (some .undef)

def Completion.finishBreak (x : Completion) : Completion :=
  match x.kind with
  | .stop none => returned x.asValue
  | _ => x

def Completion.label (x : Completion) (name : String) : Completion :=
  if x.kind = .stop (some name) then ⟨.normal,x.value⟩ else x

def Completion.proceed (x : Completion) (labels : List String) : Bool :=
  match x.kind with
  | .normal | .next none => true
  | .next (some tag) => labels.contains tag
  | _ => false

/-- StatementList evaluation. Its right-hand side is used only if the
left reached a normal completion. The evaluator also skips its effects. -/
def append (a b : Completion) : Completion :=
  if a.kind = .normal then b.fill a.value else a

def cleanup (prior final : Completion) : Completion :=
  if final.kind = .normal then prior.withUndefined else final.withUndefined

theorem Completion.fill_kind (x : Completion) (prev : Option Scalar) :
    (x.fill prev).kind = x.kind := by
  unfold fill
  cases x.value <;> rfl

theorem Completion.replaced (x : Completion) (prior : Option Scalar) (h : x.value = none) :
    x.fill prior = ⟨x.kind,prior⟩ := by rw [fill,h]

theorem Completion.kept (x : Completion) (prior : Option Scalar) {v}
    (h : x.value = some v) : x.fill prior = x := by rw [fill,h]

theorem Completion.twice (x : Completion) (a b : Option Scalar) :
    (x.fill a).fill b = x.fill (a.or b) := by
  obtain ⟨k,r⟩ := x
  cases r <;> cases a <;> rfl

theorem Completion.hasValue (x : Completion) :
    x.withUndefined = ⟨x.kind,some x.asValue⟩ := by
  obtain ⟨k,r⟩ := x
  cases r <;> rfl

theorem append_empty (c : Completion) : append c empty = c := by
  obtain ⟨k,v⟩ := c
  cases k <;> rfl

theorem empty_append (c : Completion) : append empty c = c := by
  obtain ⟨k,v⟩ := c
  cases v <;> rfl

theorem append_undefined (x : Completion) (normal : x.kind = .normal) :
    append x undefined = undefined := by rw [append,ite_eq_left normal]; rfl

theorem append_abrupt (x y : Completion) (stop : x.kind ≠ .normal) :
    append x y = x := by rw [append,ite_eq_right stop]

theorem append_assoc (x y z : Completion) :
    append (append x y) z = append x (append y z) := by
  obtain ⟨a,v⟩ := x
  obtain ⟨b,w⟩ := y
  obtain ⟨k,r⟩ := z
  cases a <;> cases b <;> cases w <;> cases r <;> rfl

theorem cleanup_normal (prior : Completion) (v : Option Scalar) :
    cleanup prior ⟨.normal,v⟩ = ⟨prior.kind,some prior.asValue⟩ := prior.hasValue

theorem cleanup_abrupt (prior final : Completion) (stop : final.kind ≠ .normal) :
    cleanup prior final = ⟨final.kind,some final.asValue⟩ := by
  rw [cleanup,ite_eq_right stop,Completion.hasValue]

theorem empty_break (prior : Scalar) :
    (append (returned prior) ⟨.stop none,none⟩).finishBreak = returned prior := rfl

theorem undefined_break (prior : Scalar) :
    (append (returned prior) (Completion.withUndefined ⟨.stop none,none⟩)).finishBreak =
      undefined := rfl

end JsProof.Test262.Completions
