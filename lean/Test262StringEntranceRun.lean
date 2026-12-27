import ObjectStringEntrance
import Test262StringGuard

/-! Each assertion resolves an unmodified intrinsic and evaluates the
receiver and optional form before starting conversion. A protocol call
in this fragment omits its pattern. The ordinary fallback can therefore
start immediately after the nullish check in either protocol edition. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000

namespace JsProof.Test262.StringEntrance
open Objects
open StringScripts (World Argument operations)
open Strings.Entrance (Failure)
open PrimitiveHome (key)

inductive Method where
  | protocol (m : Strings.Protocol.Method)
  | normalize
  | lower
  | upper
  deriving Lean.ToExpr, Repr, DecidableEq

def Method.target : Method → StringGuard.Method
  | .protocol m => .protocol m
  | .normalize => .normalize
  | .lower => .lower
  | .upper => .upper

def Method.form : Method → List Objects.Value → Option (Option Objects.Value)
  | .normalize,[] => some (some .undef)
  | .normalize,[v] => some (some v)
  | _,[] => some none
  | _,_ => none

def Gated (h : World) (v : Objects.Value) : Method → Prop
  | .protocol m =>
    ∀ (ops : Strings.Protocol.Ops StringScripts.State) ed,
      Strings.Protocol.Executed ed ops ⟨m,v,.undef,.undef⟩ h
        ((if Strings.nullish v then .typeError else .normal none),h)
  | _ => True

theorem gated (h : World) (v : Objects.Value) (m : Method) : Gated h v m := by
  cases m with
  | protocol method => exact fun ops ed => Strings.Entrance.omitted method ops ed h v
  | _ => exact True.intro

inductive Expected where
  | typeError
  | rangeError
  | harness
  deriving Lean.ToExpr, Repr

def observe (h : World) : Failure → Expected → Bool
  | .typeError,.typeError | .rangeError,.rangeError => true
  | .thrown (.object i),.harness =>
    match StringScripts.lookup h i (key "constructor") with
    | some (.normal (.object 5),_) => true
    | _ => false
  | _,_ => false

inductive Observed (h : World) : Failure → Expected → Prop where
  | typeError : Observed h .typeError .typeError
  | rangeError : Observed h .rangeError .rangeError
  | harness : Get StringScripts.getter h i (key "constructor") (.object i) 3
      (.normal (.object 5),u) → Observed h (.thrown (.object i)) .harness

theorem observed (ok : observe h error expectation = true) :
    Observed h error expectation := by
  unfold observe at ok
  split at ok
  next => exact .typeError
  next => exact .rangeError
  next =>
    split at ok
    next hit => exact .harness (StringScripts.lookup_iff.mp hit)
    next => cases ok
  next => cases ok

structure Action where
  receiver : Argument
  args : List Argument
  expected : Expected
  deriving Lean.ToExpr, Repr

def pristine (h : World) (m : Method) :=
  decide (h.node 13 = some (StringGuard.origin m.target) ∧
    h.node 25 = some StringGuard.function ∧ h.node 26 = some StringGuard.functionPrototype)

theorem methods (ok : pristine h m = true) : StringGuard.Methods m.target h := by
  apply StringGuard.methods
  unfold StringGuard.Standard
  exact of_decide_eq_true ok

def step (h : World) (m : Method) (a : Action) : Option World := do
  if pristine h m then
    let (v,t) ← StringScripts.evaluate a.receiver h
    let (xs,u) ← StringScripts.arguments a.args t
    let form ← m.form xs
    let (.stop error,w) ← Strings.Entrance.run operations u v form | none
    if observe w error a.expected then some w else none
  else none

def Step (h : World) (m : Method) (a : Action) (w : World) :=
  StringGuard.Methods m.target h ∧
  ∃ v t xs u form error, StringScripts.evaluate a.receiver h = some (v,t) ∧
    StringScripts.Arguments a.args t xs u ∧ m.form xs = some form ∧ Gated u v m ∧
    Strings.Entrance.Stopped operations u v form error w ∧ Observed w error a.expected

theorem stepped (ok : step h m a = some w) : Step h m a w := by
  unfold step at ok
  split at ok
  next ready =>
    obtain ⟨⟨v,t⟩,receiver,tail⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨xs,u⟩,args,rest⟩ := Assign.bind_some_iff.mp tail
    obtain ⟨form,input,more⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,run,done⟩ := Assign.bind_some_iff.mp more
    split at done
    next error state =>
      split at done
      next witness =>
        cases done
        exact ⟨methods ready,v,t,xs,u,form,error,receiver,StringScripts.arguments_iff.mp args,
          input,gated ..,Strings.Entrance.stopped_iff.mpr (Strings.Entrance.run_iff.mp run),
          observed witness⟩
      next => cases done
    next => cases done
  next => cases ok

end JsProof.Test262.StringEntrance
