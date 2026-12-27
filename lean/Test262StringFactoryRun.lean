import Test262StringFactoryStart
import Test262StringCaught

/-! A single invocation after construction. The original new object
is the receiver even for an inherited method. Either a comparison or
a catch observes the trace in the resulting state. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringFactory
open Objects
open StringScripts (World State)
open StringCalls (Test Method Input remember lastMethod)
open StringAbrupt (site)
open Values (Datum)

inductive Expected where
  | normal (test : Test)
  | caught (g : StringCaught.Guard)
  deriving Lean.ToExpr

structure Program where
  build : Build
  method : Method
  args : List Input
  expected : Expected
  deriving Lean.ToExpr

def Program.initial (p : Program) :=
  match p.expected with
  | .normal _ => StringCalls.initial
  | .caught g => remember g.result .undef StringCalls.initial

def Program.call (p : Program) := StringCaught.call p.build.instanceName p.args

def observe (m : Method) (e : Expected) (out : Strings.Trace State) : Bool :=
  match e,out.result with
  | .normal test,.normal d =>
    test.check d && (if m = lastMethod then StringCalls.hasRoom out.events else true)
  | .caught g,.throwValue (.primitive (.text s)) => StringCaught.observe g s out.heap
  | _,_ => false

inductive Observed (m : Method) (f : Frame) (h : World) (plan : Strings.Plan) :
    Expected → Strings.Trace State → Prop where
  | normal : test.Holds d → (m = lastMethod → StringCalls.Room events) →
      Observed m f h plan (.normal test) ⟨.normal d,t,events⟩
  | caught : StringCaught.Observed g s t →
      Strings.Threw f.ops (.primitive (.text s)) h plan.ignoreAnswer events t →
      Observed m f h plan (.caught g) ⟨.throwValue (.primitive (.text s)),t,events⟩

theorem observed {f : Frame} (hit : Strings.Plan.run f.ops h plan = some out)
    (ok : observe m e out = true) : Observed m f h plan e out := by
  obtain ⟨res,t,events⟩ := out
  cases e with
  | normal test =>
    cases res with
    | normal d =>
      obtain ⟨cmp,room⟩ := (Bool.and_eq_true ..).mp ok
      refine .normal (Test.holds cmp) ?_
      intro eq
      rw [ite_eq_left eq] at room
      exact StringCalls.has_room room
    | _ => cases ok
  | caught =>
    cases res with
    | throwValue v =>
      cases v with
      | primitive d =>
        cases d with
        | text s => exact .caught (StringCaught.observed ok) (Strings.threw_iff.mpr hit).ignore
        | _ => cases ok
      | _ => cases ok
    | _ => cases ok

def run (p : Program) : Option Bool := do
  let f ← setup p.build p.initial
  let (r,vs,h) ← StringCoercion.resolve (site p.method) f.scope.heap p.call
  let out ← (p.method.plan r vs).run f.ops h
  return observe p.method p.expected out

def check (p : Program) := decide (run p = some true)

def Verified (p : Program) :=
  let m := p.method
  Properties.Method.mk ["String","prototype"] m.name m.name m.arity ∈ Properties.standard "String" ∧
  ∃ f i vs h out, Prepared p.build p.initial f ∧
    f.scope.heap.extra.read p.build.instanceName = some (.object i) ∧
    StringCoercion.Ready (site m) f.scope.heap p.call (.object i) vs h ∧
    Strings.Executes f.ops h (m.plan (.object i) vs) out ∧
    Strings.Effects f.ops h out.events out.result out.heap ∧
    Observed m f h (m.plan (.object i) vs) p.expected out

theorem receiver {p : Program} {f : Frame} (start : Prepared p.build p.initial f)
    (ready : StringCoercion.Ready (site p.method) f.scope.heap p.call r vs h) :
    ∃ i, f.scope.heap.extra.read p.build.instanceName = some (.object i) ∧ r = .object i := by
  obtain ⟨_,_,_,_,_,_,i,_,_,_,_,_,_,_,_,_,_,_,read⟩ := start
  obtain ⟨t,_,lookup,_⟩ := ready
  have eq : (do return (← f.scope.heap.extra.read p.build.instanceName,f.scope.heap)) =
      some (r,t) := lookup
  rw [read] at eq
  cases eq
  exact ⟨i,read,rfl⟩

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  obtain ⟨f,setup,rest⟩ := Assign.bind_some_iff.mp (of_decide_eq_true ok)
  obtain ⟨⟨r,vs,h⟩,call,next⟩ := Assign.bind_some_iff.mp rest
  have start := prepared setup
  have ready := StringCoercion.ready call
  obtain ⟨i,read,eq⟩ := receiver (p := p) start ready
  subst r
  obtain ⟨out,run,done⟩ := Assign.bind_some_iff.mp next
  have exactStep := Strings.run_iff.mp run
  exact ⟨StringCalls.specified _,f,i,vs,h,out,start,read,ready,exactStep,
    Strings.effects exactStep,observed run (Option.some.inj done)⟩

end JsProof.Test262.StringFactory
