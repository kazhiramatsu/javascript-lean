import ObjectStringBuildLaws
import Test262StringPosition

/-! Bind the intrinsic to its §18 standard entry. All argument
expressions are evaluated before the first receiver conversion.
The answer can only be observed on the resulting heap. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringBuild
open Objects
open Strings.Build (Method Execution)
open StringScripts (State World Argument)
open Values (Datum Text)

def resolve : String → Option Method
  | "concat" => some .concat
  | "repeat" => some .times
  | "padStart" => some (.padding .start)
  | "padEnd" => some (.padding .finish)
  | _ => none

def method (name : String) := (resolve name).filter (fun m => decide (m.name = name))

def Listed (m : Method) :=
  Properties.Method.mk ["String","prototype"] m.name m.name 1 ∈ Properties.standard "String"

theorem specified (m : Method) : Listed m := by
  cases m with
  | concat => exact StringPosition.listed 19 rfl
  | times => exact StringPosition.listed 29 rfl
  | padding side =>
    cases side with
    | start => exact StringPosition.listed 28 rfl
    | finish => exact StringPosition.listed 27 rfl

structure Application where
  name : String
  explicitThis : Bool
  receiver : Argument
  args : List Argument
  deriving Repr, Lean.ToExpr

abbrev Report := Strings.Build.Report State
def capacity : Nat := 4096

def Application.run (app : Application) (h : World) : Option Report := do
  let (x,t) ← StringScripts.evaluate app.receiver h
  let m ← method app.name
  if app.explicitThis || StringScripts.direct t x then
    let (args,u) ← StringScripts.arguments app.args t
    m.run capacity StringScripts.operations u x args
  else none

def Applied (app : Application) (h : World) (out : Report) : Prop :=
  ∃ x t m args u, StringScripts.evaluate app.receiver h = some (x,t) ∧
    method app.name = some m ∧ Listed m ∧
    (app.explicitThis || StringScripts.direct t x) = true ∧
    StringScripts.Arguments app.args t args u ∧
    Execution StringScripts.operations u (m.recipe capacity x args) out ∧
    ∀ s, out.result = .value s → Text.Representable s

theorem applied (ok : Application.run app h = some out) : Applied app h out := by
  obtain ⟨⟨x,t⟩,recv,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨m,known,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next valid =>
    obtain ⟨⟨args,u⟩,passed,run⟩ := Assign.bind_some_iff.mp rest
    refine ⟨x,t,m,args,u,recv,known,specified m,valid,StringScripts.arguments_iff.mp passed,
      Strings.Build.run_iff.mp run,?_⟩
    obtain ⟨c,v,events⟩ := out
    intro s eq
    change c = .value s at eq
    cases eq
    exact Strings.Build.normal_text run
  next => cases rest

inductive Expected where
  | same (d : Datum)
  | previous (name : String)
  | typeError
  | rangeError
  | harness
  deriving Repr, Lean.ToExpr

def test (out : Report) : Expected → Bool
  | .same want => match out.result with
    | .value s => Harness.same (.text s) want
    | _ => false
  | .previous name => match out.result, out.heap.extra.read name with
    | .value s,some (.primitive want) => Harness.same (.text s) want
    | _,_ => false
  | .typeError => decide (out.result = .typeError)
  | .rangeError => decide (out.result = .rangeError)
  | .harness => match out.result with
    | .throwValue (.object i) =>
      match StringScripts.lookup out.heap i (PrimitiveHome.key "constructor") with
      | some (.normal (.object j),_) => decide (j = 5)
      | _ => false
    | _ => false

inductive Observed (out : Report) : Expected → Prop where
  | same : out.result = .value s → Observed out (.same (.text s))
  | previous : out.result = .value s →
      out.heap.extra.read name = some (.primitive (.text s)) → Observed out (.previous name)
  | typeError : out.result = .typeError → Observed out .typeError
  | rangeError : out.result = .rangeError → Observed out .rangeError
  | harness : out.result = .throwValue (.object i) →
      Get StringScripts.getter out.heap i (PrimitiveHome.key "constructor") (.object i) 3
        (.normal (.object 5),t) → Observed out .harness

theorem observed (ok : test out want = true) : Observed out want := by
  cases want with
  | same d =>
    rw [test] at ok
    split at ok
    next yes =>
      cases (Harness.same_iff _ _).mp ok
      exact .same yes
    next => cases ok
  | previous name =>
    rw [test] at ok
    split at ok
    next hit seen =>
      cases (Harness.same_iff _ _).mp ok
      exact .previous hit seen
    next => cases ok
  | typeError => exact .typeError (of_decide_eq_true ok)
  | rangeError => exact .rangeError (of_decide_eq_true ok)
  | harness =>
    rw [test] at ok
    split at ok
    next i hit =>
      split at ok
      next j t seen =>
        have eq : j = 5 := of_decide_eq_true ok
        cases eq
        exact .harness hit (StringScripts.lookup_iff.mp seen)
      next => cases ok
    next => cases ok

end JsProof.Test262.StringBuild
