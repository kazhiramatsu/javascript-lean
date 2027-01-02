import JModelProxyCallReads
import Test262ProxyDelegateCheck

/-! A forwarded call must reach the right ordinary target. The
Reflect path carries a newly allocated, fully read argument array.
The method path looks up Function.prototype.call before invocation. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyDelegated
open Objects (Heap ObjectId Key Outcome)
open Objects.Assign (indexKey lengthKey)
open Objects.Proxies.Forward (Arguments listSite)
open Objects.BoundForward (Call)
open Flow (Runs)
open Flow.Linear (machine effect sequence runs_iff)
open ProxyTransit (V named)
open ProxyCaller (get)
open ProxyCommit (Stage stage)
open Test262.ProxyForward (inert callId targetId contextId arrayProto links outerId otherId)
open Test262.GeneratorMeta (num key unpack repack guarded)
open Test262.ProxyDelegate
variable {h u t : Memory} {i j : ObjectId} {v : V}
  {body : Call State} {self : V} {args : List V}

def Arrived (h : Memory) (name : String) :=
  ∃ u, Stage (ProxyTransit.route links (named name) 3 outerId) h (.ordinary targetId) u

theorem arrived {name} : Reached h name ↔ Arrived h name := by
  constructor
  · rintro ⟨n,u,bound,path⟩
    exact ⟨u,stage.mpr ((ProxyTransit.arrives (ProxyTransit.names _)).mpr ⟨n,bound,path⟩)⟩
  · rintro ⟨u,done⟩
    obtain ⟨n,bound,path⟩ := (ProxyTransit.arrives (ProxyTransit.names _)).mp (stage.mp done)
    exact ⟨n,u,bound,path⟩

def Applied (body : Call State) (self : V) (args : List V) (h : Memory) (v : V) (t : Memory) :=
  Stage (ProxyCaller.call (directCall body) (named "apply")
    (ProxyCaller.handle (directCall body).trap) self args 3 outerId) h v t

theorem applied : Applied body self args h v t ↔
    Objects.Proxies.Forward.call (directCall body) 3 h outerId self args = some (.normal v,t) :=
  stage.trans (ProxyCaller.call_iff (m:=directCall body) (sel:=named "apply")
    (ProxyTransit.names _) (ProxyCaller.handles _) _ _ _ _)

def Method (body : Call State) (self : V) (args : List V) (h : Memory) (v : V) (t : Memory) :=
  ∃ f, Runs machine (get outerId (key "call")) h f h ∧
    Test262.Properties.same f (.object callId) = true ∧ Applied body self args h v t

theorem method : Method body self args h v t ↔
    methodCall body h self args = some (.normal v,t) := by
  unfold methodCall
  constructor
  · rintro ⟨f,found,ok,ran⟩
    refine repack (ProxyCaller.get_iff.mp found).1 (repack (x:=()) ?_ ?_)
    · rw [guard,ite_eq_left ok]; rfl
    · rw [Objects.FunctionDispatch.run,show active h outerId = true from rfl]
      exact applied.mp ran
  · intro run
    obtain ⟨f,read,left⟩ := unpack run
    obtain ⟨_,ok,done⟩ := unpack left
    rw [Objects.FunctionDispatch.run,show active h outerId = true from rfl] at done
    exact ⟨f,ProxyCaller.get_iff.mpr ⟨read,rfl⟩,guarded ok,applied.mpr done⟩

end JsProof.JSCert.Registered.ProxyDelegated
