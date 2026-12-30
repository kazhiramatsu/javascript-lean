import Test262StringPaddingLoopRealm
import Test262RoundMV

/-! Literal targets and fillers are evaluated in order. Array literals
are dense and the pristine array conversion goes through join. Every
direct call has its own unobservable, non-escaping temporaries. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
namespace JsProof.Test262.StringPaddingLoop
open Objects
open Objects.Strings.Build
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open Values (Datum Text Number)

inductive Argument where
  | plain (arg : StringScripts.Argument)
  | decimal (l : RoundMV.Literal)
  | triple (a b c : Datum)
  deriving Repr, Lean.ToExpr

def Argument.run : Argument → StringScripts.Eval Objects.Value
  | .plain arg => StringScripts.evaluate arg
  | .decimal l => fun h => do return (.primitive (.number (← RoundMV.evaluate l)),h)
  | .triple a b c => StringCalls.array [a,b,c]

def Argument.Denotes (h : World) (x : Objects.Value) (t : World) : Argument → Prop
  | .plain arg => StringScripts.evaluate arg h = some (x,t)
  | .decimal l => ∃ n, RoundMV.Stable l n ∧ x = .primitive (.number n) ∧ t = h
  | .triple a b c => ∃ o, Arrays.Constructs (some 1)
      ([a,b,c].map Objects.Value.primitive) (some o) ∧ (x,t) = StringScripts.fresh h o

theorem denoted (ok : Argument.run arg h = some (x,t)) : Argument.Denotes h x t arg := by
  cases arg with
  | plain => exact ok
  | decimal l =>
    obtain ⟨n,yes,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact ⟨n,RoundMV.evaluate_iff.mp yes,rfl,rfl⟩
  | triple => exact StringCalls.constructed ok

def arguments (h : World) : List Argument → Option (List Objects.Value × World)
  | [] => some ([],h)
  | x::xs => do
    let (v,t) ← x.run h
    let (vs,u) ← arguments t xs
    return (v::vs,u)

inductive Arguments : World → List Argument → List Objects.Value → World → Prop
  | done : Arguments h [] [] h
  | more : Argument.Denotes h v t x → Arguments t xs vs u → Arguments h (x::xs) (v::vs) u

theorem supplied (ok : arguments h xs = some (vs,u)) : Arguments h xs vs u := by
  induction xs generalizing h vs with
  | nil => cases ok; exact .done
  | cons x xs ih =>
    obtain ⟨⟨v,t⟩,yes,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨_,_⟩,more,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact .more (denoted yes) (ih more)

structure Direct where
  side : Side
  text : Text
  args : List Argument
  expected : Option Text
  deriving Repr, Lean.ToExpr

def Direct.want (d : Direct) : Finish :=
  match d.expected with
  | some s => .value s
  | none => .typeError

def Direct.run (d : Direct) : Option (Report State) := do
  let (vs,h) ← arguments initial d.args
  (Method.padding d.side).run StringBuild.capacity StringCalls.ops h (FillLoop.text d.text) vs

def Direct.success (d : Direct) :=
  match d.run with
  | some out => decide (out.result = d.want)
  | none => false

def Direct.Passes (d : Direct) :=
  Available d.side ∧ ∃ vs h out, Arguments initial d.args vs h ∧
    Execution StringCalls.ops h
      ((Method.padding d.side).recipe StringBuild.capacity (FillLoop.text d.text) vs) out ∧
    out.result = d.want

theorem direct_pass (ok : Direct.success d = true) : Direct.Passes d := by
  unfold Direct.success at ok
  cases eq : d.run with
  | none => rw [eq] at ok; cases ok
  | some out =>
    rw [eq] at ok
    obtain ⟨⟨vs,h⟩,args,step⟩ := Assign.bind_some_iff.mp eq
    exact ⟨available d.side,vs,h,out,supplied args,run_iff.mp step,of_decide_eq_true ok⟩

structure Borrow where
  side : Side
  target : Nat
  fill : Text
  deriving Repr, Lean.ToExpr

def Borrow.args (b : Borrow) := [FillLoop.number b.target, FillLoop.text b.fill]

def Borrow.recipe (b : Borrow) (x : Objects.Value) :=
  (Method.padding b.side).recipe StringBuild.capacity x b.args

def Borrow.BadReceivers (b : Borrow) :=
  Available b.side ∧
  Execution StringCalls.ops initial (b.recipe .undef) ⟨.typeError,initial,[]⟩ ∧
  Execution StringCalls.ops initial (b.recipe (.primitive .null)) ⟨.typeError,initial,[]⟩

theorem nullish (b : Borrow) : b.BadReceivers :=
  ⟨available _,.typeError,.typeError⟩

structure Proxy where
  config : Trap
  call : Borrow
  expected : Text
  deriving Repr, Lean.ToExpr

def Proxy.run (p : Proxy) := (p.call.recipe (.object 30)).run (trapOps p.config) proxied

def Proxy.success (p : Proxy) :=
  match p.run with
  | none => false
  | some out => decide (out.result = Finish.value p.expected) &&
      decide (out.heap.extra.ticks = ["value","text","symbol"])

def Proxy.Passes (p : Proxy) :=
  Available p.call.side ∧ ∃ out,
    Execution (trapOps p.config) proxied (p.call.recipe (.object 30)) out ∧
    out.result = Finish.value p.expected ∧ out.heap.extra.ticks = ["value","text","symbol"]

theorem proxy_pass (ok : Proxy.success p = true) : Proxy.Passes p := by
  unfold Proxy.success at ok
  cases eq : p.run with
  | none => rw [eq] at ok; cases ok
  | some out =>
    rw [eq] at ok
    obtain ⟨yes,log⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨available _,out,run_iff.mp eq,of_decide_eq_true yes,of_decide_eq_true log⟩

end JsProof.Test262.StringPaddingLoop
