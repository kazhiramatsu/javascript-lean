import ObjectDateCallNow
import Test262DateAppearanceRealm
import Test262NumberSurfaceConstants

/-! Evaluate each simple argument before the call. The clock may give
a different reading at every step. No time-zone strings are compared. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.DateCallType
open Objects Objects.Dates
open GeneratorMeta (V key str ascii)
open Values (Text)
open NumberSurface (Constant)

inductive Arg where
  | natural (n : Nat)
  | undef | nil | nan | positive | negative
  deriving Lean.ToExpr

def field (k : Constant) : Key × Descriptor :=
  (key k.name,.data (.primitive (.number k.value)) false false false)

def number : Object :=
  {prototype := some 3, properties := [field .nan,field .positive,field .negative]}

def initial := (DateAppearance.initial false ()).push number none

inductive Evaluated : Arg → V → Prop where
  | natural : Evaluated (.natural n) (.primitive (.number (.ofNat n)))
  | undef : Evaluated .undef .undef
  | nil : Evaluated .nil (.primitive .null)
  | nan : IntrinsicOwn.Reads initial.heap 12 (key "NaN") (.primitive (.number .nan)) →
      Evaluated .nan (.primitive (.number .nan))
  | positive : IntrinsicOwn.Reads initial.heap 12 (key "POSITIVE_INFINITY")
      (.primitive (.number .posInfinity)) → Evaluated .positive (.primitive (.number .posInfinity))
  | negative : IntrinsicOwn.Reads initial.heap 12 (key "NEGATIVE_INFINITY")
      (.primitive (.number .negInfinity)) → Evaluated .negative (.primitive (.number .negInfinity))

inductive ValuesOf : List Arg → List V → Prop where
  | done : ValuesOf [] []
  | more : Evaluated a v → ValuesOf rest xs → ValuesOf (a::rest) (v::xs)

theorem evaluated (a : Arg) : ∃ v, Evaluated a v := by
  cases a with
  | natural n => exact ⟨_,.natural⟩
  | undef => exact ⟨_,.undef⟩
  | nil => exact ⟨_,.nil⟩
  | nan => exact ⟨_,.nan (fun call => get_iff.mpr rfl)⟩
  | positive => exact ⟨_,.positive (fun call => get_iff.mpr rfl)⟩
  | negative => exact ⟨_,.negative (fun call => get_iff.mpr rfl)⟩

theorem values (args : List Arg) : ∃ xs, ValuesOf args xs := by
  induction args with
  | nil => exact ⟨_,.done⟩
  | cons a rest ih =>
    obtain ⟨_,head⟩ := evaluated a
    obtain ⟨_,tail⟩ := ih
    exact ⟨_,.more head tail⟩

structure Row where
  args : List Arg
  expected : Text
  deriving Lean.ToExpr

abbrev Program := List Row
def check (p : Program) := p.all fun r => decide (r.expected = ascii "string")

inductive Runs (display : CallNow.Format) (clock : Nat → CallNow.Reading) :
    Nat → Program → Prop where
  | done : Runs display clock n []
  | step : ValuesOf r.args xs →
      CallNow.Steps display (clock n) initial xs (.normal v,initial) →
      IntrinsicType.Observed initial.heap DateAppearance.callable .typeOf v
        (.primitive (.text r.expected)) →
      Runs display clock (n+1) rest → Runs display clock n (r::rest)

theorem run (display clock) (n : Nat) {p} (ok : check p = true) : Runs display clock n p := by
  induction p generalizing n with
  | nil => exact .done
  | cons r rest ih =>
    rw [check,List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨xs,vs⟩ := values r.args
    have label : r.expected = ascii "string" := of_decide_eq_true ok.1
    refine .step vs (CallNow.executed ..) (.typeOf ?_) (ih (n+1) ok.2)
    rw [label];rfl

def Verified (p : Program) :=
  initial.heap.node 0 = some (DateAppearance.ctor 1) ∧ DateAppearance.callable 0 = true ∧
  ∀ display clock, Runs display clock 0 p

theorem verified {p} (ok : check p = true) : Verified p :=
  ⟨rfl,rfl,fun display clock => run display clock 0 ok⟩

end JsProof.Test262.DateCallType
