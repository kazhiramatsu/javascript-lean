import Test262AtomicWaitGateLaws

/-!
Assertion messages are data from the source. The model verifies their method name, argument order and error class while checking the actual outcome independently.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicWaitGate
open Objects.TypedArrays (Element Fixed Witness)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Target Request Location Fault Read)

def Layout.name (l : Layout) := if l.big then "i64a" else "i32a"

def Arg.label : Arg → Text
  | .natural n => ascii (toString n)
  | .negative n => ascii ("-" ++ toString n)
  | .fraction => ascii "-7.999"
  | .infinity true => ascii "-Infinity"
  | .infinity false => ascii "Infinity"
  | .bigZero => ascii "0n"
  | .symbol none => ascii "Symbol()"
  | .symbol (some text) => ascii "Symbol(\"" ++ text ++ ascii "\")"
  | .trap name => ascii name.name

def Tail.label : Tail → Text
  | .notify x => x.label
  | .wait _ x y => x.label ++ ascii ", " ++ y.label

def Call.label (l : Layout) (c : Call) : Text :=
  ascii ("Atomics." ++ c.tail.op.name ++ "(" ++ l.name ++ ", ") ++ c.index.label ++
    ascii ", " ++ c.tail.label ++ ascii ")"

def errorName : Fault → String
  | .test262Error => "Test262Error"
  | .typeError => "TypeError"
  | .rangeError => "RangeError"

def Answer.label (l : Layout) (c : Call) : Answer → Option Text
  | .zero => some (c.label l ++ ascii " returns 0")
  | .raised f =>
    if c.tail.op = .waitAsync then
      some ([96] ++ c.label l ++ [96] ++ ascii (" throws a " ++ errorName f ++ " exception"))
    else none

structure Probe where
  call : Call
  expected : Answer
  message : Option Text
  deriving Lean.ToExpr, Repr

structure Context where
  announces : Bool
  layout : Layout
  defs : Declarations
  deriving Lean.ToExpr, Repr

structure Program where
  context : Context
  probes : List Probe
  deriving Lean.ToExpr, Repr

def Probe.valid (ctx : Context) (p : Probe) :=
  p.call.valid ctx.layout ctx.defs &&
  decide (decide (p.call.tail.op = .waitAsync) = ctx.announces) &&
  decide (p.message = p.expected.label ctx.layout p.call)

def Probe.accepts (ctx : Context) (p : Probe) : Bool :=
  p.valid ctx && match (p.call.route ctx.layout ctx.defs).next with
    | .done a => decide (a = p.expected)
    | .pending _ => false

def Probe.history (ctx : Context) (p : Probe) := (p.call.route ctx.layout ctx.defs).log

def Probe.Checked (ctx : Context) (p : Probe) :=
  p.valid ctx = true ∧ Stops ctx.layout ctx.defs p.call p.expected (p.history ctx)

theorem accepted_iff {p : Probe} : p.accepts ctx = true ↔ p.Checked ctx := by
  rw [Probe.accepts,Bool.and_eq_true,Probe.Checked,← route_iff,Probe.history]
  cases p.call.route ctx.layout ctx.defs with
  | mk next log =>
    cases next with
    | pending p => constructor <;> rintro ⟨_,bad⟩ <;> cases bad
    | done a =>
      constructor
      · rintro ⟨valid,eq⟩
        have answer : a = p.expected := of_decide_eq_true eq
        exact ⟨valid,by rw [answer]⟩
      · rintro ⟨valid,eq⟩
        exact ⟨valid,decide_eq_true (Next.done.inj (Route.mk.inj eq).1)⟩

end JsProof.Test262.AtomicWaitGate
