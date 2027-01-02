import JModelProxyDelegateGetter

/-! A local distinction at the observation boundary, with no claim
that this heap is produced by a parsed subclass constructor. Its
prototype chain passes instanceof but never finds isBar. -/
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

def bare : Memory :=
  ⟨[{prototype := some 1},{prototype := none}] ++ List.replicate 9 {prototype := none} ++
    [{properties := [(key "prototype",.fresh (.object 1))]}],{}⟩

theorem extra_check_needed :
    observeSecond .plain bare 0 = some [.undef] ∧
    ¬ Marker bare 0 (key "isBar") ∧ checkAt .plain bare 0 = false := by
  refine ⟨rfl,?_,rfl⟩
  intro evidence
  obtain ⟨t,read⟩ := marker.mp evidence
  have missing : Objects.get seeMark bare 0 (key "isBar") (.object 0) bare.nodes.length =
      some (.normal .undef,bare) := rfl
  rw [missing] at read
  cases read

end JsProof.JSCert.Registered.ProxyDelegated
