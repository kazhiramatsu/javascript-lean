import FlowClassRegExpAttemptGuard
import FlowClassIndexedLoop
import FlowLinearIsolate
import Test262RegExpDot

/-! The tests for one object see all side effects of earlier tests.
    The array element determines which receiver and flags are in scope. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpDot.DotFlow
open Objects
open Objects.Iteration
open Objects.RegExpDot (admitted)
open StringScripts (World State proto)
open StringScripts.StringFlow (Code V allocate)
open Flow (Runs)
open Flow.Linear (machine Confirms expectTrue sequence effect isolate)
open RegExpAttempt.AttemptFlow (assertion exact_test)
open RegExpMatch.AccessFlow (check_effect checked)

def ask (p : Literal) (i : ObjectId) (q : Query) : Code Unit :=
  (expectTrue (admitted q.input)).bind fun _ =>
    assertion p.mode.unicode (context p i) q.input q.result

theorem ask_iff {p i h q t} : Runs machine (ask p i q) h () t ↔ test p i h q = some t := by
  rw [ask,Flow.Linear.runs_iff,(Confirms.test ..).thenDo,test]
  cases admitted q.input
  · exact ⟨fun no => (by cases no),fun no => (by cases no)⟩
  exact Flow.Linear.runs_iff.symm.trans exact_test

def rows (p : Literal) (i : ObjectId) (qs : List Query) :=
  Flow.Series.compile (ask p i) qs

theorem checks_iff {p i h qs t} :
    Runs machine (rows p i qs) h () t ↔ checks p i h qs = some t := by
  unfold rows
  induction qs generalizing h with
  | nil =>
    rw [Flow.Series.empty,checks]
    exact ⟨fun eq => congrArg some eq,Option.some.inj⟩
  | cons q qs ih =>
    rw [Flow.Series.cons,checks,Option.bind_eq_bind,Assign.bind_some_iff]
    exact ⟨fun ⟨_,one,last⟩ => ⟨_,ask_iff.mp one,ih.mp last⟩,
      fun ⟨_,one,last⟩ => ⟨_,ask_iff.mpr one,ih.mpr last⟩⟩

def visit (p : Program) (v : V) : Code Unit :=
  if v = .object a then rows p.first a p.body
  else if v = .object b then rows p.second b p.body
  else .blocked "unexpected array element"

theorem body_models (p) : Flow.IndexedLoop.Models (visit p) (action p) := by
  intro v h t
  rw [visit,action]
  by_cases first : v = .object a
  · rw [ite_eq_left first,ite_eq_left first]; exact checks_iff
  rw [ite_eq_right first,ite_eq_right first]
  by_cases second : v = .object b
  · rw [ite_eq_left second,ite_eq_left second]; exact checks_iff
  rw [ite_eq_right second,ite_eq_right second]
  exact ⟨fun no => (by cases no),fun no => (by cases no)⟩

end JsProof.Test262.RegExpDot.DotFlow
