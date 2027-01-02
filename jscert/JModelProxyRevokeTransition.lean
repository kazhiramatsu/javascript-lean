import JModelProxyRevokeObserve

/-! The revoker first releases the retained proxy. Clearing the
link is a second, separate write. The call then fails at routing,
before a handler or a target frame can be entered. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyRevocation
open Objects (Heap ObjectId Key Outcome)
open Objects.Proxies.Forward.Revocation (Store State release revoke)
open Flow (Runs)
open Flow.Linear (effect sequence runs_iff expansion)
open ProxyTransit (V named)
open ProxyCommit (Stage stage)
open Test262.ProxyForward (inert innerId targetId handlerId resultId otherId)
open Test262.GeneratorMeta (key unpack repack)
open Test262.ProxyRevoke
variable {h t : Store} {i : ObjectId} {v : V} {k : String}
open Objects.Proxies.Forward (call)
open Objects.Proxies.Forward.Revocation (no_dispatch twice)
open Flow.VM (start Trace)

def clear : Flow.Linear.Code Store V :=
  .read fun h => match h.extra.retained with
    | none => .done .undef
    | some _ => .write (release h) (.read fun u =>
        .write {u with extra.slot := .revoked} (.done .undef))

def Released (h t : Store) :=
  Trace expansion (start clear h) (start (.done .undef) t)

theorem release_iff : Released h t ↔ revoke h = (.normal .undef,t) := by
  rw [Released,Flow.Linear.trace_iff,clear,effect,revoke]
  cases h.extra.retained with
  | none | some => constructor <;> intro e <;> cases e <;> rfl

theorem idempotent (step : Released h t) : Released t t := by
  have eq := twice h
  rw [release_iff.mp step] at eq
  exact release_iff.mpr eq

def Attempt (n i : Nat) (self : V) (args : List V) :=
  ProxyCaller.call machine (named "apply") (ProxyCaller.handle machine.trap) self args n i

theorem call_iff {n self args status} :
    Runs Flow.Linear.machine (Attempt n i self args) h status t ↔
    call machine n h i self args = some (status,t) :=
  ProxyCaller.call_iff (m:=machine) (sel:=named "apply")
    (ProxyTransit.names _) (ProxyCaller.handles _) _ _ _ _

theorem no_callee (stopped : machine.links h i = .revoked)
    (n : Nat) (self : V) (args : List V) :
    Runs Flow.Linear.machine (ProxyTransit.route machine.links (named "apply") (n+1) i)
        h .typeError h ∧
    Runs Flow.Linear.machine (Attempt (n+1) i self args) h .typeError h ∧
    ∀ status t, Runs Flow.Linear.machine (Attempt (n+1) i self args) h status t →
      status = .typeError ∧ t = h := by
  have reply := no_dispatch (m:=machine) stopped self args n
  refine ⟨?_,call_iff.mpr reply,?_⟩
  · rw [ProxyTransit.route,Runs.read_iff,stopped]
    exact .done
  · intro status t run
    exact Prod.mk.inj (Option.some.inj ((call_iff.mp run).symm.trans reply))

def access : Flow.Linear.Code Store (Objects.Completion V) :=
  clear.bind fun _ => Attempt 2 innerId .undef []

theorem order : Runs Flow.Linear.machine access fresh .typeError post := by
  exact Runs.bind_iff.mpr ⟨.undef,post,Flow.VM.execution_iff.mp (release_iff.mpr disabled.1),
    call_iff.mpr disabled.2.2⟩

end JsProof.JSCert.Registered.ProxyRevocation
