import FlowEvalStrictnessScope
import FlowLinearGuard
import FlowSeries

/-!
An indirect eval result and the subsequent global read are checked
separately. A cut between any two strings carries the same store as an
uninterrupted sequence.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalStrictnessComposition
open Flow.Linear
open Values (Text)
open GeneratorMeta (V key num str)
open EvalResult (Site)
open AnnexEval (State)
open EvalStrictness (Place)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff globals functions lift_store
    readGlobal readGlobal_eq declare declare_eq overwrite overwrite_eq)
variable {s t u : State} {caller direct strict flag : Bool} {site : Site} {text : Text}
  {v : V} {c : EvalResult.Completion} {pos : Place}
open EvalStrictness (UnitBody readBody start reference throwMissing ctor errWorld afterBlock caught
    Increment Scenario)


open EvalStrictness (Before countWorld)
variable {item : Increment} {first : Before} {n : Nat}

theorem required {p : Prop} [Decidable p] {x : Code State Unit} :
    Trace (require p x) s () t ↔ p ∧ Trace x s () t :=
  Flow.VM.execution_iff.trans
    (require_iff.trans (and_congr_right fun _ => Flow.VM.execution_iff.symm))

def observe (item : Increment) : Code State Unit :=
  (readGlobal "count").bind fun v =>
    insist (Properties.same v (num item.expected)) (.done ())

theorem observe_iff :
    Trace (observe item) s () t ↔ item.observed s = some true ∧ s = t := by
  rw [Trace,trace_iff,observe,sequence,readGlobal_eq,Increment.observed]
  cases AnnexEval.own s.globals "count" with
  | none => exact ⟨(fun h => nomatch h),fun h => nomatch h.1⟩
  | some v =>
    dsimp only [Option.map,Option.bind,Bind.bind]
    cases Properties.same v (num item.expected) with
    | false => exact ⟨(fun h => nomatch h),fun h => nomatch h.1⟩
    | true =>
      constructor
      · intro h;cases h;exact ⟨rfl,rfl⟩
      · rintro ⟨_,rfl⟩;rfl

def advance (caller : Bool) (item : Increment) (first : Before) (n : Nat) :
    Code State Unit :=
  (invoke ⟨caller,false⟩ item.text).bind fun pair =>
    require (pair = (⟨false,.count first⟩,.normal (num n)) ∧ item.expected = n) (observe item)

theorem advance_iff :
    Trace (advance caller item first n) s () t ↔
    item.hits first n ∧ EvalStrictness.invoke ⟨caller,false⟩ item.text s = some (.normal (num n),t) ∧
    item.observed t = some true := by
  rw [advance,bind_iff]
  constructor
  · rintro ⟨pair,u,call,guarded⟩
    obtain ⟨⟨rfl,expected⟩,observed⟩ := required.mp guarded
    obtain ⟨saw,rfl⟩ := observe_iff.mp observed
    obtain ⟨read,invoked⟩ := invoke_iff.mp call
    exact ⟨⟨read,expected⟩,invoked,saw⟩
  · rintro ⟨⟨read,expected⟩,invoked,saw⟩
    exact ⟨_,_,invoke_iff.mpr ⟨read,invoked⟩,
      required.mpr ⟨⟨rfl,expected⟩,observe_iff.mpr ⟨saw,rfl⟩⟩⟩

abbrev Entry := Increment × Before × Nat

def series (caller : Bool) :=
  Flow.Series.compile (fun x : Entry => advance caller x.1 x.2.1 x.2.2)

theorem append {xs ys : List Entry} : Trace (series caller (xs ++ ys)) s () t ↔
    ∃ u, Trace (series caller xs) s () u ∧ Trace (series caller ys) u () t :=
  Flow.Series.trace_append

def setupCount : Code State Unit :=
  (globals.lift id (declare (key "count") false)).bind fun _ =>
    globals.lift id (overwrite "count" (num 0))

theorem setupCount_eq : store setupCount start = some (countWorld 0) := rfl

end JsProof.Test262.EvalStrictnessComposition
