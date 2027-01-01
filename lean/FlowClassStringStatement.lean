import FlowClassStringAssert

/-! Evaluate the receiver before resolving its method. Operands are
    evaluated in order, independently of subsequent conversions and
    their possible failures. The observer reads the call's final heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringScripts.StringFlow
open Objects
open Flow.Linear (effect sequence fetch insist machine emit expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open PrimitiveHome (key)
variable {M : Type} {lib : Library M} {m : Flow.StringPlan.Methods State}

def bindName (name : String) (writable : Bool) (x : Argument) : Code Unit :=
  (operand x).bind fun v => .read fun h =>
    insist (h.extra.binding name).isNone <|
      let count := writable && decide (v = .primitive (.number .posZero))
      .write {h with extra.locals := ⟨name,v,count⟩ :: h.extra.locals} (.done ())

theorem bind_effect (name writable x h) :
    effect (bindName name writable x) h = (define name writable x h).map receipt := by
  rw [bindName,define]
  apply Flow.Linear.Gate.value (operand_effect x h)
  intro v t
  rw [effect]
  apply allow
  intro _
  rfl

def invokePlan (m : Flow.StringPlan.Methods State) (lib : Library M)
    (method : M) (r : V) (args : List Argument) (want : Expected) : Code Unit :=
  (Flow.Events.compile operand args).bind fun vs =>
    (Flow.StringPlan.compile m lib.ops (lib.plan method r vs)).bind fun out =>
      assertResult out.result want

theorem invoke_effect (ok : Flow.StringPlan.Models m lib.ops) (method r args want h) :
    effect (invokePlan m lib method r args want) h = (do
      let (vs,t) ← arguments args h
      let out ← (lib.plan method r vs).run lib.ops t
      if Expected.test out want then some out.heap else none).map receipt := by
  rw [invokePlan]
  apply Flow.Linear.Gate.value (arguments_effect args h)
  intro vs t
  rw [sequence,Flow.StringPlan.compile_effect ok]
  dsimp only
  cases (lib.plan method r vs).run lib.ops t
  · rfl
  · rename_i out
    exact (assert_effect out want).again

def command (m : Flow.StringPlan.Methods State) (lib : Library M) : Statement → Code Unit
  | .bind name writable x => bindName name writable x
  | .capture _ name => fetch (lib.method name) fun _ => .done ()
  | .typeOf name want => fetch (lib.method name) fun _ =>
    expectTrue (decide (want = Assignments.ascii "function"))
  | .read name d => .read fun h =>
    match h.extra.read name with
    | some (.primitive v) => expectTrue (Harness.same v d)
    | _ => .blocked "unreadable primitive"
  | .invoke name explicitThis target args want =>
    (operand target).bind fun receiver => fetch (lib.method name) fun method =>
      .read fun t => insist (explicitThis || direct t receiver) <|
        invokePlan m lib method receiver args want

theorem command_effect (ok : Flow.StringPlan.Models m lib.ops) (s h) :
    effect (command m lib s) h = (step lib h s).map receipt := by
  cases s with
  | bind => exact bind_effect ..
  | capture id name =>
    rw [command,step]
    cases lib.method name <;> rfl
  | typeOf name want =>
    rw [command,step]
    apply found
    intro _
    by_cases hit : want = Assignments.ascii "function"
    · rw [decide_eq_true hit,ite_eq_left hit]
      rfl
    rw [decide_eq_false hit,ite_eq_right hit]
    rfl
  | read name d =>
    rw [command,effect,step]
    cases h.extra.read name with
    | none => rfl
    | some v =>
      cases v <;> try rfl
      exact (Confirms.test _ _).again
  | invoke name explicitThis target args want =>
    rw [command,step]
    apply Flow.Linear.Gate.value (operand_effect target h)
    intro v t
    apply found
    intro method
    rw [effect]
    cases explicitThis || direct t v
    · rfl
    · exact invoke_effect ok _ _ _ _ _

end JsProof.Test262.StringScripts.StringFlow
