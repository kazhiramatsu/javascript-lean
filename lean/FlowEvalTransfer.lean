import FlowAnnexEvalCells
import Test262EvalResultTransfer

/-!
Shared PerformEval boundary for the source profiles. A compiler for
the parsed body supplies a plan over the actual environment. The outer
plan handles the non-string case before any string compilation gate,
inherited and directive strictness, rejection, and UpdateEmpty. A
throw preserves the body heap and bypasses the caller's normal path.

The argument and completion split follows the structure of ES5
JsInterpreter.v 1966–1994 and JsPrettyRules.v 3282–3316. These are
independent ECMA-262 edition 16 rules for the closed EvalResult
grammars, without an embedding of an ES5 interpreter or its axioms.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalTransfer
open Flow.Linear
open Values (Text)
open GeneratorMeta (V)
open EvalResult (Site Engine Decoded asText transfer)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {P S : Type} {e : Engine P S} {strings : Bool} {site : Site}
  {v : V} {s t : S} {out : EvalResult.Completion} {input : Text}


abbrev Compiler (P S : Type) := Bool → Bool → P → Code S EvalResult.Completion

def Models (e : Engine P S) (emit : Compiler P S) :=
  ∀ direct strict p s, effect (emit direct strict p) s = e.eval direct strict p s

variable {emit : Compiler P S}

def enter (emit : Compiler P S) (site : Site) : Decoded P → Code S EvalResult.Completion
  | .syntaxError => .done .syntaxError
  | .empty => .done (.normal .undef)
  | .body directive program =>
    (emit site.direct (site.strict directive) program).bind fun result => .done (transfer result)

def perform (e : Engine P S) (emit : Compiler P S) (strings : Bool)
    (site : Site) (arg : V) : Code S EvalResult.Completion :=
  match asText arg with
  | none => .done (.normal arg)
  | some text => insist strings (fetch (e.parse text) (enter emit site))

theorem perform_eq (modeled : Models e emit) (strings : Bool) (site : Site) (arg : V) (s : S) :
    effect (perform e emit strings site arg) s = EvalResult.perform e strings site arg s := by
  rw [perform,EvalResult.perform]
  cases asText arg with
  | none => rfl
  | some text =>
    dsimp only
    cases strings with
    | false => rfl
    | true =>
      cases e.parse text with
      | none => rfl
      | some parsed =>
        cases parsed with
        | empty | syntaxError => rfl
        | body directive program =>
          dsimp only [insist,fetch,enter,ite_true,Bind.bind,Option.bind,guard]
          rw [ite_eq_left rfl,sequence,modeled]
          cases e.eval site.direct (site.strict directive) program s <;> rfl

theorem perform_iff (modeled : Models e emit) :
    Trace (perform e emit strings site v) s out t ↔ EvalResult.Performs e strings site v s out t := by
  rw [Trace,trace_iff,perform_eq modeled,EvalResult.perform_iff]

theorem identity (no : asText v = none) :
    Trace (perform e emit strings site v) s out t ↔ out = .normal v ∧ t = s := by
  rw [perform,no,done_iff]
  exact and_congr eq_comm eq_comm

theorem denied (str : asText v = some input) :
    ¬ Trace (perform e emit false site v) s out t := by
  rw [Trace,trace_iff,perform,str]
  exact fun bad => nomatch bad

theorem unsupported (str : asText v = some input) (unknown : e.parse input = none) :
    ¬ Trace (perform e emit strings site v) s out t := by
  rw [Trace,trace_iff,perform,str]
  dsimp only
  rw [unknown]
  cases strings <;> exact fun bad => nomatch bad

theorem invalid (str : asText v = some input) (bad : e.parse input = some .syntaxError) :
    Trace (perform e emit true site v) s out t ↔ out = .syntaxError ∧ t = s := by
  rw [perform,str]
  dsimp only
  rw [bad]
  exact done_iff.trans (and_congr eq_comm eq_comm)

theorem body_iff {directive : Bool} {program : P} (str : asText v = some input)
    (read : e.parse input = some (.body directive program)) :
    Trace (perform e emit true site v) s out t ↔
      ∃ c, Trace (emit site.direct (site.strict directive) program) s c t ∧ transfer c = out := by
  rw [perform,str]
  dsimp only
  rw [read]
  change Trace ((emit site.direct (site.strict directive) program).bind
    fun c => .done (transfer c)) s out t ↔ _
  rw [bind_iff]
  constructor
  · rintro ⟨c,mid,run,done⟩
    obtain ⟨eq,rfl⟩ := done_iff.mp done
    exact ⟨c,run,eq⟩
  · rintro ⟨c,run,eq⟩
    exact ⟨_,_,run,done_iff.mpr ⟨eq,rfl⟩⟩

theorem transfer_throw {directive : Bool} {program : P} (str : asText v = some input)
    (read : e.parse input = some (.body directive program)) (err : V) :
    Trace (perform e emit true site v) s (.thrown err) t ↔
      Trace (emit site.direct (site.strict directive) program) s (.thrown err) t := by
  rw [body_iff str read]
  constructor
  · rintro ⟨c,run,eq⟩
    cases c <;> cases eq
    exact run
  · exact fun run => ⟨_,run,rfl⟩

end JsProof.Test262.EvalTransfer
