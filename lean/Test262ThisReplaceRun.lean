import Test262ThisReplaceEffect

/-!
A strict wrapper calling replace does not make the previously declared callback strict. A returned function inherits the strictness of its defining code. Independent of the checking surface, the string comparison precedes the read of x.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThisReplace
open GeneratorMeta (key ascii num str flag unpack repack)
open DescriptorScripts (V)
open Objects (Object ObjectId Descriptor Heap)
open JsProof.Objects.Strings
open StringScripts (State World getter)
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open ThisForward (Reader)

inductive Route where
  | named (force : Bool)
  | around (force caller : Bool)
  | returned (factory force : Bool)
  deriving Lean.ToExpr

def Route.path : Route → List ThisNest.Closure
  | .named d | .around d _ => [⟨.declaration,d⟩]
  | .returned factory d => [⟨.immediate,factory⟩,⟨.immediate,d⟩]

def Route.mode (strict : Bool) (r : Route) := ThisNest.effective strict r.path

theorem outside (strict d caller : Bool) :
    Route.mode strict (.around d caller) = Route.mode strict (.named d) := rfl

theorem inside (strict d : Bool) : Route.mode strict (.returned true d) = true := by
  cases strict <;> rfl

structure Program where
  route : Route
  input : Input
  expected : Text
  undefinedValue : Bool
  guarded : Bool
  deriving Lean.ToExpr

def Program.mode (strict : Bool) (p : Program) := p.route.mode strict

def Program.count (p : Program) := if p.guarded then 0 else 2

def same (guarded : Bool) (x y : V) :=
  if guarded then GeneratorMeta.strict x y else Properties.same x y

theorem strings (guarded : Bool) (a b : Text) :
    same guarded (text a) (text b) = true ↔ a = b := by
  cases guarded
  · rw [same,ite_eq_right (by decide),Properties.same_iff]
    exact ⟨fun eq => (by cases eq;rfl),fun eq => congrArg text eq⟩
  · change decide (Values.Datum.text a = Values.Datum.text b) = true ↔ _
    rw [decide_eq_true_eq]
    exact ⟨fun eq => (by cases eq;rfl),fun eq => congrArg Values.Datum.text eq⟩

theorem value (guarded mode expected : Bool) :
    same guarded (receiver mode) (receiver expected) = true ↔ mode = expected := by
  cases guarded <;> cases mode <;> cases expected <;> decide

structure ResultFrame where
  trace : Functional.Trace State
  position : Nat

/-- Validate the single-hit fragment after computing the ordinary
replace operation. Compare its result before reading the global x. -/
def run (strict : Bool) (p : Program) : Option ResultFrame := do
  let .true := (allowed p.input.replacement) | none
  let out ← p.input.apply (p.mode strict)
  let .normal s := out.result | none
  let [i] := out.attempted | none
  let .true := (same p.guarded (text s) (text p.expected)) | none
  let (.normal x,_) ← read out.heap | none
  let .true := (same p.guarded x (receiver p.undefinedValue)) | none
  pure ⟨out,i⟩

structure Runs (strict : Bool) (p : Program) (out : ResultFrame) : Prop where
  valid : allowed p.input.replacement = true
  executed : p.input.apply (p.mode strict) = some out.trace
  matched : out.trace.attempted = [out.position]
  returned : out.trace.result = .normal p.expected
  correct : p.mode strict = p.undefinedValue

theorem Runs.effects (ok : Runs strict p out) :
    p.input.Evaluated (p.mode strict) out.trace ∧
    p.expected = p.input.assembled out.position ∧
    ∃ h, Witness p.input (p.mode strict) out.trace out.position h :=
  let ran := StringCallback.evaluated ok.executed
  ⟨ran,assembled ok.valid ran ok.returned ok.matched,performed ok.valid ran ok.returned ok.matched⟩

theorem Runs.observed (ok : Runs strict p out) :
    read out.trace.heap = some (.normal (receiver p.undefinedValue),out.trace.heap) := by
  obtain ⟨_,_,_,hit⟩ := ok.effects
  rw [← ok.correct]
  exact Objects.get_iff.mp hit.updated.now

theorem run_iff : run strict p = some out ↔ Runs strict p out := by
  constructor
  · intro ok
    cases good : allowed p.input.replacement with
    | false => rw [run,good] at ok; cases ok
    | true =>
      rw [run,good] at ok
      change (p.input.apply (p.mode strict)).bind _ = _ at ok
      obtain ⟨trace,called,ok⟩ := unpack ok
      split at ok
      next s result =>
        split at ok
        next i atIndex =>
          have ran := StringCallback.evaluated called
          obtain ⟨_,hit⟩ := performed (a := p.input) good ran result atIndex
          have readBack := Objects.get_iff.mp hit.updated.now
          cases returned : same p.guarded (text s) (text p.expected) with
          | false => rw [returned] at ok; cases ok
          | true =>
            change read trace.heap = _ at readBack
            rw [returned,readBack] at ok
            dsimp only [Bind.bind,Option.bind] at ok
            cases actual : same p.guarded (receiver (p.mode strict)) (receiver p.undefinedValue) with
            | false => rw [actual] at ok; cases ok
            | true =>
              rw [actual] at ok
              cases ok
              rw [(strings ..).mp returned] at result
              exact ⟨good,called,atIndex,result,(value ..).mp actual⟩
        next => cases ok
      next => cases ok
  · intro ok
    rw [run,ok.valid,ok.executed]
    dsimp only [Bind.bind,Option.bind]
    rw [ok.returned,ok.matched]
    dsimp only
    rw [(strings ..).mpr rfl,ok.observed]
    dsimp only
    rw [(value ..).mpr rfl]
    rfl

theorem Runs.unique (a : Runs strict p x) (b : Runs strict p y) : x = y :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

end JsProof.Test262.ThisReplace
