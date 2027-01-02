import JModelProxyActiveBody

/-! Connect the actual trap body to the general call protocol, with
the callback pre-state and the argument-array values recoverable. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyActive
open Objects (Heap ObjectId Key Outcome)
open Objects.Assign (indexKey)
open Objects.Proxies.Forward (Arguments listSite)
open Flow (Runs)
open Flow.Linear (machine effect runs_iff sequence effect_of_implements fetch)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain lift atomic)
open ProxyTransit (V Code named Select Selects Caller)
open ProxyCaller (get get_eq)
open ProxyCommit (Stage stage)
open Test262.ProxyForward (Memory trapId handlerId targetId resultId callId arrayProto links
  otherId outerId setup enabled unpackArgs beginCall selector)
open Test262.GeneratorMeta (num key)
open Test262.CallbackScripts (add)
variable {h u t : Memory} {src : Kind} {i : ObjectId} {v : V} {p : Script}

theorem trap_eq (src i self args h) :
    effect (trap src i self args) h = Test262.ProxyForward.trap src h i self args := by
  rw [trap,effect]
  unfold Test262.ProxyForward.trap
  rw [guard]
  by_cases yes : i = trapId ∧ self = .object handlerId ∧ h.extra.entered = false
  · rw [ite_eq_left yes,ite_eq_left yes,Flow.Linear.lookup]
    cases unpackArgs src.build args with
    | none => rfl
    | some frame =>
      obtain ⟨value,id⟩ := frame
      cases src with
      | saved | constant => rfl
      | total build entry a b =>
        dsimp only [Option.bind_eq_bind,Option.bind_some,pure,Pure.pure,body,effect,enter]
        rw [Flow.Linear.lookup]
        cases add h.extra.count (num 1) with
        | none => rfl
        | some n => exact total_eq build id (capture (enter h) n value)
  · rw [ite_eq_right yes,ite_eq_right yes]; rfl

theorem performs (src) : ProxyCaller.Performs (trap src) (Test262.ProxyForward.trap src) := by
  intro f self args h out t
  rw [runs_iff,trap_eq]

theorem entered {self args out}
    (run : Runs machine (trap src i self args) h out t) :
    i = trapId ∧ self = .object handlerId ∧ h.extra.entered = false ∧
      ∃ value id, unpackArgs src.build args = some (value,id) ∧
        Runs machine (body src value id) (enter h) out t := by
  rw [trap,Runs.read_iff] at run
  by_cases yes : i = trapId ∧ self = .object handlerId ∧ h.extra.entered = false
  · rw [ite_eq_left yes] at run
    cases hit : unpackArgs src.build args <;> rw [hit] at run
    · cases run
    · rename_i frame
      exact ⟨yes.1,yes.2.1,yes.2.2,frame.1,frame.2,rfl,Runs.write_iff.mp run⟩
  · rw [ite_eq_right yes] at run; cases run

theorem read_both {build out} (run : Runs machine (total build i) h out t) :
    ∃ a b value, Runs machine (get i (indexKey 0)) h a h ∧
      Runs machine (get i (indexKey 1)) h b h ∧ add a b = some value ∧
      Runs machine (finish build value) h out t := by
  obtain ⟨a,u,one,tail⟩ := Runs.bind_iff.mp run
  cases ProxyCaller.preserved one
  obtain ⟨b,v,two,rest⟩ := Runs.bind_iff.mp tail
  cases ProxyCaller.preserved two
  cases sum : add a b <;> rw [sum] at rest
  · cases rest
  · exact ⟨_,_,_,one,two,sum,rest⟩

end JsProof.JSCert.Registered.ProxyActive
