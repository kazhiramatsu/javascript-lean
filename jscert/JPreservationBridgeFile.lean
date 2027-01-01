import JPreservationBridgeTrace

/-!
File-level interface for an existing Test262 CompletionFlow replay.
'none' is outside the shared syntax. A false verdict has a comparison
witness and must not be counted as a failed Edition 16 assertion.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

open JsProof.Test262.Completions.Flow (Statement)
open JsProof.Test262.Runtime (Lexeme)

open JsProof.Test262.Completions (Assertion Observation World)
open JsProof.Test262.Completions.Flow (driver)

variable {cfg : Input} {strict : Bool} {prior : Constant} {p : Construct}
    {a : Assertion} {obs : Observation} {w t : World}
    {tests : List Assertion} {events : List Observation} {source : String}


def agreement (strict : Bool) (a : Assertion) : Option Bool :=
  (translate strict a.text).map fun pair => pair.2.payload.isSome

def Results (cfg : Input) (strict : Bool)
    (tests : List Assertion) (events : List Observation) : Prop :=
  ∀ (i : Nat) (a : Assertion) (b : Bool), tests[i]? = some a → agreement strict a = some b →
    ∃ obs prior p file o, events[i]? = some obs ∧
      Pairing cfg strict a obs prior p file o ∧
      (observe (o.val.atN 1) = scalar a.expected ↔ b = true)

theorem Pairs.results (h : Pairs cfg strict tests events) : Results cfg strict tests events := by
  intro i a b found seen
  unfold agreement at seen
  cases ok : translate strict a.text with
  | none => rw [ok] at seen; cases seen
  | some pair =>
    rw [ok] at seen
    cases seen
    obtain ⟨o,file,out,item,rel⟩ := h i a found pair.1 pair.2 ok
    exact ⟨_,_,_,_,_,item,rel,rel.agreement⟩

theorem from_check (bridge : Projects (Execution.Derives cfg))
    (checked : Completions.check (driver false) strict tests = true) :
    ∃ os u, Completions.Sequence (driver false) strict {} tests os u ∧
      os.length = tests.length ∧ Pairs cfg strict tests os ∧ Results cfg strict tests os := by
  obtain ⟨os,u,run⟩ := Completions.checked.mp checked
  have all := sequence_pairs bridge run
  exact ⟨os,u,run,run.length,all,all.results⟩

structure FileEvidence (cfg : Input) (strict : Bool) (source : String)
    (tests : List Assertion) (events : List Observation) (target : World) : Prop where
  parsed : ∃ ts, LexedWith Completions.lexAll strict source ts ∧ Completions.parse ts = some tests
  run : Completions.Sequence (driver false) strict {} tests events target
  nonempty : tests ≠ []
  length : events.length = tests.length
  pairs : Pairs cfg strict tests events
  results : Results cfg strict tests events

theorem from_pass (bridge : Projects (Execution.Derives cfg))
    (pass : Completions.Pass (driver false) strict source) :
    ∃ tests events target, FileEvidence cfg strict source tests events target := by
  obtain ⟨ts,as,os,u,lex,read,run,ne,len,_⟩ := pass.observed
  have all := sequence_pairs bridge run
  exact ⟨as,os,u,⟨ts,lex,read⟩,run,ne,len,all,all.results⟩

theorem replay {src header body : String} {ts : Completions.Tokens}
    (bridge : Projects (Execution.Derives cfg))
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : Completions.lexAll body = .ok ts) (read : Completions.parse ts = some tests)
    (ok : Completions.both (driver false) tests = true) (strict : Bool) :
    ∃ events target, FileEvidence cfg strict (script strict src) tests events target := by
  have checked : Completions.check (driver false) strict tests = true := by
    rw [Completions.both,Bool.and_eq_true] at ok
    cases strict
    · exact ok.1
    · exact ok.2
  obtain ⟨os,u,run,len,pairs,results⟩ := from_check bridge checked
  exact ⟨os,u,⟨ts,lexedWith Completions.lexAll bind comment lex strict,read⟩,run,
    Completions.nonempty read,len,pairs,results⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison
