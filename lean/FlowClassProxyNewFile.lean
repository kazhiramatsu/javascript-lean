import FlowClassProxyNewRun

/-! The trace carries the complete world and the original assertion
    log. Linked and the event count follow from execution itself. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10500
namespace JsProof.Test262.ProxyCreate.NewFlow
open Objects
open GeneratorMeta (V key str flag)
open Flow.Linear (effect sequence fetch insist emit machine)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Gate

def Success (helper : Helpers) (p : Program) : Prop :=
  p.commands.any Command.observes = true ∧
    ∃ events t, Executed (start helper) p.commands events t

theorem success_iff {helper p} : Success helper p ↔ p.Success helper := by
  constructor
  · rintro ⟨seen,es,t,ran⟩
    have eq := trace_iff.mp ran
    exact ⟨seen,es,t,eq,eq.count⟩
  · rintro ⟨seen,es,t,ran,_⟩
    exact ⟨seen,es,t,trace_iff.mpr ran⟩

def Pass (helper : Helpers) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Success helper p

theorem pass_iff {helper strict effective} :
    Pass helper strict effective ↔ ProxyCreate.Pass helper strict effective := by
  constructor
  · rintro ⟨ts,p,lex,read,ok⟩
    exact ⟨ts,p,lex,read,success_iff.mp ok⟩
  · rintro ⟨ts,p,lex,read,ok⟩
    exact ⟨ts,p,lex,read,success_iff.mpr ok⟩

def tryRevoked (i fuel : Nat) : Code (V × V × Reply) :=
  (shape (.proxy i)).bind fun before =>
  (release i).bind fun _ =>
  (release i).bind fun _ =>
  (shape (.proxy i)).bind fun after =>
  (applyFunction (fuel+1) (.proxy i)).bind fun answer =>
    .done (before.typeOf,after.typeOf,answer)

theorem revoked_callable {s : World} {i c} (hit : cell s.cells i = some c)
    (linked : Linked s.cells) (held : c.held = true)
    (callable : c.shape.canCall = true) (fuel : Nat) :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (tryRevoked i fuel) s)
      (Flow.VM.start (.done (str "function",str "function",.error .revoked)) (revoked s i)) := by
  have link : c.held = (c.function.isSome && c.slots.isSome) := linked.lookup hit
  have attached := (Bool.and_eq_true _ _).mp (link.symm.trans held)
  obtain ⟨once,twice⟩ := revoke_twice (s := s) hit attached.1
  have first := shape_effect (.proxy i) s
  have last := shape_effect (.proxy i) (revoked s i)
  have cap : s.shape (.proxy i) = some c.shape := by rw [World.shape,hit]; rfl
  unfold Reads at first last
  rw [cap] at first
  rw [shape_preserved hit] at last
  rw [Flow.Linear.trace_iff,tryRevoked,sequence,first]
  dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
  rw [sequence,released,once]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,released,twice]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,last]
  dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
  rw [sequence,call_effect,call_after_revoke hit held callable]
  dsimp only [Shape.typeOf,Option.bind_eq_bind,Option.bind_some]
  rw [callable]
  rfl

end JsProof.Test262.ProxyCreate.NewFlow
