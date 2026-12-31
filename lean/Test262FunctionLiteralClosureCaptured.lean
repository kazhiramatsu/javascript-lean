import Test262FunctionLiteralClosureProduct

/-! Calls cannot exchange the two object identities. Receiver and lexical capture judgments hold for either script mode. SameValue distinguishes signed zeros. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionLiteralClosure
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionReturn (Env Frame enter)
open Values (Number)

def Observed (p : Invocation) := ∀ strict,
  p.state.x.receiver ≠ p.state.y.receiver ∧ p.state.x.callback ≠ p.state.y.callback ∧
  ∃ a b, Called strict p.state.heap p.state.x p.actual p.z a ∧
    Called strict p.state.heap p.state.y p.expected p.z b ∧ signed p.opposite b = a

theorem observed {p} (hit : runCalls p = some true) : Observed p := by
  obtain ⟨a,left,r⟩ := unpack hit
  obtain ⟨b,right,r⟩ := unpack r
  intro strict
  have ds := distinct p.z p.minusX p.minusY
  obtain ⟨rx,ry⟩ := received strict p.z p.minusX p.minusY p.actual p.expected
  obtain ⟨zx,zy⟩ := shared strict p.z p.minusX p.minusY p.actual p.expected
  exact ⟨ds.1,ds.2.1,a,b,⟨rx,zx,left⟩,⟨ry,zy,right⟩,
    (Number.sameValue_iff _ _).mp (Option.some.inj r)⟩

end JsProof.Test262.FunctionLiteralClosure
