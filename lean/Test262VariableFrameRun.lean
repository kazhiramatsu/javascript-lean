import Test262VariableFrameSelect
import Test262IfChoiceRule

/-!
Read the branch observations and the final ordinary global descriptors. Every successful Script ends with an if guard whose condition evaluates to false. Its value is undefined, including in strict mode.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.VariableFrame
open Objects (Object)
open GeneratorMeta (key unpack repack)
open VariableHoist (allocate)
open LexicalDynamic (put)

def sharedObject (p : Pair) : Object :=
  { properties := [(key "__var",slot p.second.shared)] }

def probes (p : Pair) : List V :=
  [stringValue p.first.seen,stringValue p.first.outside,
   stringValue p.second.seen,stringValue p.second.outside]

def actual (p : Pair) : List V :=
  [stringValue p.first.shared,stringValue p.initial,
   stringValue p.second.shared,stringValue p.second.shared]

def runFrames (strict : Bool) (p : Pair) : Option Object := do
  let g ← put (allocate false [key "__var"]) (key "__var") (stringValue p.initial)
  let (seen,v) ← observeLevels strict p
  guard (seen = probes p)
  put g (key "__var") v

theorem frames_iff {strict p g} : runFrames strict p = some g ↔
    actual p = probes p ∧ g = sharedObject p := by
  let start : Object := {properties := [(key "__var",slot p.initial)]}
  have setup : put (allocate false [key "__var"]) (key "__var") (stringValue p.initial) =
      some start := rfl
  have last : put start (key "__var") (stringValue p.second.shared) =
      some (sharedObject p) := rfl
  constructor
  · intro h
    obtain ⟨_,ok,h⟩ := unpack h
    rw [setup] at ok
    cases ok
    obtain ⟨_,trace,h⟩ := unpack h
    rw [level_trace] at trace
    cases trace
    obtain ⟨_,same,h⟩ := unpack h
    rw [last] at h
    cases h
    exact ⟨ScopeEval.allowed same,rfl⟩
  · rintro ⟨same,rfl⟩
    unfold actual at same
    exact repack setup (repack (level_trace strict p)
      (repack (x := ()) (by rw [guard,ite_eq_left same]; rfl) last))

inductive Program where
  | choices (p : Choices)
  | frames (p : Pair)
  | selection (p : Selection)
  deriving Lean.ToExpr

def execute (strict : Bool) : Program → Option Object
  | .choices p => runChoices p
  | .frames p => runFrames strict p
  | .selection p => runSelection p

def expected : Program → Object
  | .choices p => late p.last
  | .frames p => sharedObject p
  | .selection p => installed p

def comparisons : Program → Prop
  | .choices p => comparePrior p (prior p) = some (false,prior p)
  | .frames p => actual p = probes p
  | .selection p => (if p.test then p.here else p.there) = p.here

theorem execute_iff {strict p g} :
    execute strict p = some g ↔ comparisons p ∧ g = expected p := by
  cases p
  · exact choices_iff
  · exact frames_iff
  · exact selection_iff

def check (p : Program) : Bool := decide (execute false p = some (expected p))

def completion (strict : Bool) (p : Program) : Option (TryFlow.Outcome Object V) := do
  let g ← execute strict p
  TryFlow.condition .undef GeneratorMeta.truth
    (fun s => some (.ok (GeneratorMeta.flag false),s))
    (TryFlow.raise VariableHoist.failure) TryFlow.empty g

theorem completed {p strict g} (ok : execute strict p = some g) :
    completion strict p = some (.normal (some .undef),g) :=
  repack ok (TryFlow.no_else (x := GeneratorMeta.flag false) rfl rfl)

def Observed (p : Program) := comparisons p ∧ ∀ strict,
    completion strict p = some (.normal (some .undef),expected p)

theorem check_iff {p} : check p = true ↔ Observed p := by
  rw [check,decide_eq_true_eq,execute_iff]
  exact ⟨fun h => ⟨h.1,fun _ => completed (execute_iff.mpr h)⟩,fun h => ⟨h.1,rfl⟩⟩

end JsProof.Test262.VariableFrame
