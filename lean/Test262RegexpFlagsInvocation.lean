import Test262RegexpFlagsAllocation

/-! Direct RegExp property lookup goes through the ordinary descriptor
search. An extracted getter can be called with any admitted receiver.
Observers can inspect either the returned text, effects of getter reads
or the class of an exception. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.RegexpFlags
open Objects
open Values (Text)

inductive Pattern where
  | literal (rx : StringFlags.Literal)
  | empty (flags : Text)
  deriving Repr, Lean.ToExpr

def Pattern.codes : Pattern → Text
  | .literal rx => rx.codes
  | .empty flags => flags

def Pattern.valid : Pattern → Bool
  | .literal rx => rx.valid
  | .empty flags => StringFlags.legal flags && !(flags.contains 117 && flags.contains 118)

inductive Input where
  | direct (rx : Pattern)
  | call (arg : Expr)
  deriving Repr, Lean.ToExpr

def invoke (h : World) : Input → Option (Outcome State Objects.Value)
  | .direct rx =>
    if rx.valid then
      let (i,t) := newPattern h rx.codes
      RegExpFlags.access getter StringFlags.accessor 3 t i Strings.Protocol.flags
    else none
  | .call arg =>
    if h.extra.captured = some StringFlags.accessor then do
      let (v,t) ← expr h arg
      RegExpFlags.run getter 3 t v
    else none

inductive Invoked (h : World) : Input → Outcome State Objects.Value → Prop where
  | direct {rx : Pattern} : rx.valid = true → newPattern h rx.codes = (i,t) →
      h.node i = none → t.node i = some StringFlags.literal →
      StringFlags.original t.extra.scope i = some rx.codes →
      RegExpFlags.Accessed getter StringFlags.accessor 3 t i Strings.Protocol.flags out →
      Invoked h (.direct rx) out
  | call : h.extra.captured = some StringFlags.accessor → Evaluated h arg v t →
      RegExpFlags.Executed getter 3 t v out → Invoked h (.call arg) out

theorem invoked (ok : invoke h input = some out) : Invoked h input out := by
  cases input with
  | direct rx =>
    rw [invoke] at ok
    split at ok
    next valid =>
      have alloc := allocated h rx.codes
      exact .direct valid rfl alloc.1 alloc.2.1 alloc.2.2 (RegExpFlags.access_iff.mp ok)
    next => cases ok
  | call arg =>
    rw [invoke] at ok
    split at ok
    next ready =>
      obtain ⟨⟨v,t⟩,hit,ran⟩ := Assign.bind_some_iff.mp ok
      exact .call ready (evaluated hit) (RegExpFlags.run_iff.mp ran)
    next => cases ok

inductive Expected where
  | returned (units : Text)
  | log (units : Text)
  | harness
  | typeError
  deriving Repr, Lean.ToExpr

def observe (out : Outcome State Objects.Value) : Expected → Bool
  | .returned text => decide (out.1 = .normal (.primitive (.text text)))
  | .log units => match out.1 with
    | .normal _ => decide (out.2.extra.emitted = units)
    | _ => false
  | .typeError => decide (out.1 = .typeError)
  | .harness => match out.1 with
    | .throwValue (.object i) =>
      decide (out.2.node i = some (StringScripts.proto 6) ∧
        out.2.node 6 = some StringHook.errorPrototype)
    | _ => false

inductive Observed (out : Outcome State Objects.Value) : Expected → Prop where
  | returned : out.1 = .normal (.primitive (.text text)) → Observed out (.returned text)
  | log : out.1 = .normal v → out.2.extra.emitted = units → Observed out (.log units)
  | error : out.1 = .typeError → Observed out .typeError
  | harness : out.1 = .throwValue (.object i) →
      Get getter out.2 i (PrimitiveHome.key "constructor") (.object i) 2 (.normal (.object 5),out.2) →
      Observed out .harness

theorem observed (ok : observe out expected = true) : Observed out expected := by
  cases expected with
  | returned => exact .returned (of_decide_eq_true ok)
  | typeError => exact .error (of_decide_eq_true ok)
  | log =>
    rw [observe] at ok
    split at ok
    next v hit => exact .log hit (of_decide_eq_true ok)
    next => cases ok
  | harness =>
    rw [observe] at ok
    split at ok
    next i raised =>
      obtain ⟨obj,parent⟩ := of_decide_eq_true ok
      exact .harness raised ⟨some ⟨6,BoxedBrand.link 5⟩,
        .parent obj rfl rfl (.own parent rfl),.data⟩
    next => cases ok

end JsProof.Test262.RegexpFlags
