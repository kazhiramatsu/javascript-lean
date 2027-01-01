import JPreservationBridgeCountdownSyntax

/-!
Require the full spelling in addition to a successful Flow parse. This
retains the declaration position and excludes other loops with the same
abstract header. The source name must occur in all three roles.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Countdown
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar Assertion Observation World Completion Event returned)
open JsProof.Test262.Completions.Flow (Statement evaluate Listed driver)
open JsProof.Test262.Runtime (Lexeme)
open Cases
open Switch (Exact)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post : St} {cx : Ctx} {strict : Bool} {a : Assertion}

def recover : (s : Completions.Flow.Script) → Option (Image Program.flow s)
  | ⟨[x],.assign y (.num 2),.block [.value v,.loop .none (.subtractOne z) .none body]⟩ => do
    let name ← Comparison.Mutable.checkedName x
    let value ← constant v
    let arm ← segment body
    if h : x = y ∧ x = z ∧ arm.val.mark.mode ≠ .stop then
      let ok : Values.Text.Representable (GeneratorMeta.ascii x) := name.property.1 ▸ name.property.2
      return ⟨⟨x,ok,value.val,arm.val,h.2.2⟩,by
        conv => lhs; rw [← h.1,← h.2.1,value.property,arm.property]
        rfl⟩
    else none
  | _ => none

def decode (strict : Bool) (src : Values.Text) : Option Program := do
  let ts ← Completions.nested src
  let script ← Completions.Flow.read false strict ts
  let parsed ← recover script
  guard (ts.map Runtime.Token.lexeme = parsed.val.spelling)
  return parsed.val

def Shared (strict : Bool) (src : Values.Text) (p : Program) :=
  ∃ ts, Completions.nested src = some ts ∧ ts.map Runtime.Token.lexeme = p.spelling ∧
    Completions.Flow.read false strict ts = some p.flow

theorem decoded {p : Program} {src : Values.Text} (ok : decode strict src = some p) :
    Shared strict src p := by
  unfold decode at ok
  obtain ⟨ts,scanned,ok⟩ := GeneratorMeta.unpack ok
  obtain ⟨view,parsed,ok⟩ := GeneratorMeta.unpack ok
  obtain ⟨pair,_,ok⟩ := GeneratorMeta.unpack ok
  obtain ⟨_,tokens,ok⟩ := GeneratorMeta.unpack ok
  have same : pair.val = p := Option.some.inj ok
  have tree := pair.property
  have exactTokens := ScopeEval.allowed tokens
  rw [same] at tree exactTokens
  exact ⟨ts,scanned,exactTokens,parsed.trans (congrArg some tree)⟩

theorem Shared.names {p : Program} {src : Values.Text} (read : Shared strict src p) :
    Completions.Flow.variableName p.name = true := by
  obtain ⟨_,_,_,parsed⟩ := read
  exact List.all_eq_true.mp (Completions.Flow.parsed parsed).2.2.2.2 p.name (.head _)

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Countdown
