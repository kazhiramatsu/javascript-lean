import Test262IteratorForeignWrapperApply

/-! Compare each pair of own result fields. The final check accepts
only an actual throw whose constructor is the script's local class. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorForeignWrapper
open Objects Values
open IteratorTrace (Memory root allocate)
open IteratorForeign (Read access read)
open GeneratorMeta (key guarded)

structure Observation where
  args : List Datum
  expected : IteratorFrom.ObjectResult
  deriving Repr, Lean.ToExpr

structure Program where
  done : Bool
  observations : List Observation
  deriving Repr, Lean.ToExpr

def run (p : Pair) (done : Bool) : List Observation → Memory → Bool
  | [],h => match leave p done h with
    | some (.throwValue (.object i),t) => access t i (key "constructor") (.object localError)
    | _ => false
  | o :: rest,h => match next p done h (o.args.map Objects.Value.primitive) with
    | some out => IteratorLive.expect (.fields o.expected) out && run p done rest out.2
    | _ => false

inductive Observed (p : Pair) (done : Bool) : List Observation → Memory → Prop where
  | finish : Leave p done h (.throwValue (.object i),t) →
      Read t i (key "constructor") (.object localError) → Observed p done [] h
  | step : next p done h (o.args.map Objects.Value.primitive) = some out →
      Next p done h out → out = allocate h (answer done (ArrayCallback.indexValue 0)) →
      IteratorLive.Expected (.fields o.expected) out → Observed p done rest out.2 →
      Observed p done (o :: rest) h

theorem observed {p done os h} (slot : p.foreign.slot = some record) (ok : run p done os h = true) :
    Observed p done os h := by
  induction os generalizing h with
  | nil =>
    rw [run] at ok
    split at ok
    next sent => exact .finish (leave_ok sent) (read ok)
    · cases ok
  | cons o rest ih =>
    rw [run] at ok
    split at ok
    next hit =>
      have a := next_ok hit
      obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp ok
      exact .step hit a (captured a slot) (IteratorLive.expected b) (ih c)
    · cases ok

def check (x : Program) :=
  match setup with
  | some (p,h) => run p x.done x.observations h
  | none => false

def Verified (x : Program) := ∃ p h, Wrapped p h ∧ Observed p x.done x.observations h

theorem verified {x} (ok : check x = true) : Verified x := by
  unfold check at ok
  split at ok
  next started =>
    have wrapped' := wrapped started
    obtain ⟨_,_,_,_,_,slot⟩ := wrapped'
    exact ⟨_,_,wrapped started,observed slot ok⟩
  · cases ok

end JsProof.Test262.IteratorForeignWrapper
