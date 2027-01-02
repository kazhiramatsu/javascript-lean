import JModelStmtEvalRealm
import FlowClassEvents

/-!
Evaluate both sides of each assertion in order. Record the observed
value and the original message, including calls of escaped arrows.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.PairEval
open Test262 Test262.StatementPairEval
open GeneratorMeta (V num key str unpack repack)
open StatementPair (Frame Place)
open Flow (Runs)
open Flow.Linear (Code machine fetch fetching require require_iff)
variable {s t u w : StatementPair.Frame} {p : StatementPairEval.Program}
  {v : V} {strict : Bool} {src input : String} {text : Values.Text}
  {extra : Option Nat} {out : StatementPairEval.Outcome}

variable {probe : Probe} {ps : List Probe} {log : StatementPairEval.Log}
  {obs : V × Option Values.Text}

def compare (probe : Probe) : Code StatementPair.Frame (V × Option Values.Text) :=
  .read fun h =>
    fetch (probe.lhs.value h) fun a =>
    fetch (probe.rhs.value h) fun b =>
    require (a = b) (.done (a,probe.message))

theorem observed :
    Runs machine (compare probe) s obs t ↔
      ∃ v, probe.lhs.value s = some v ∧ probe.rhs.value s = some v ∧
        obs = (v,probe.message) ∧ s = t := by
  rw [compare,Runs.read_iff,fetching]
  constructor
  · rintro ⟨v,a,more⟩
    obtain ⟨b,y,run⟩ := fetching.mp more
    obtain ⟨rfl,done⟩ := require_iff.mp run
    obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp done
    exact ⟨_,a,y,rfl,rfl⟩
  · rintro ⟨v,a,b,rfl,rfl⟩
    exact ⟨v,a,fetching.mpr ⟨v,b,require_iff.mpr ⟨rfl,.done⟩⟩⟩

theorem checked :
    Runs machine (Flow.Events.compile compare ps) s log t ↔
      StatementPairEval.Checked s ps log ∧ s = t := by
  constructor
  · intro ok
    induction ps generalizing log with
    | nil =>
      obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp ok
      exact ⟨.endOfList,rfl⟩
    | cons p rest ih =>
      obtain ⟨_,_,_,first,more,rfl⟩ := Flow.Events.cons.mp ok
      obtain ⟨_,a,b,rfl,rfl⟩ := observed.mp first
      obtain ⟨tail,rfl⟩ := ih more
      exact ⟨.next a b tail,rfl⟩
  · rintro ⟨all,rfl⟩
    induction all with
    | endOfList => exact .done
    | next a b _ ih =>
      exact Flow.Events.cons.mpr
        ⟨_,_,_,observed.mpr ⟨_,a,b,rfl,rfl⟩,ih,rfl⟩

theorem invocation {rhs : Right} {msg : Option Values.Text}
    (ok : Runs machine (compare ⟨.invoke,rhs,msg⟩) s obs t) :
    ∃ f : ArrowBindings.Closure, s.closure = some f ∧
      propertyRead s "result" = some (.object f.pointer) ∧
      ArrowBindings.Called f s.heap [] obs.1 s.heap ∧ t = s := by
  obtain ⟨_,hit,_,rfl,rfl⟩ := observed.mp ok
  obtain ⟨x,get,body⟩ := unpack hit
  obtain ⟨f,h,rfl,call⟩ := invoked body
  exact ⟨f,h,get,call,rfl⟩

end JsProof.JSCert.Registered.PairEval
