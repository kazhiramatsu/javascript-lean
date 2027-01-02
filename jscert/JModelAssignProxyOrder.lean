import JModelAssignProxyReturn

/-! An actual successful assignment through these two traps records
one own-property check per returned key. It cannot run a getter, a
setter, or any target write. The final log and count are computed on
the executed heaps, independently of a later comparison. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyCopy
open Objects (Heap Object ObjectId Descriptor Key Outcome)
open Objects.Assign (program Event)
open Objects.Proxies (Report)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist runs_iff)
open Flow.Linear.Commands (receipt exact_run)
open Test262.ProxyAssignments (Realm Binding hooks methods OwnTrap KeysTrap KeyTerm KeyResult)
variable {i : ObjectId} {h u t : Realm} {k : Key} {b : Binding} {A : Type}

open Objects.Proxies (honorsKeys)
variable {ks : List Key} {body : KeysTrap} {es : List Event} {v : Objects.Value}

theorem selected {body} (defn : b.traps.keys = some body) (h) :
    (hooks b).lookup h b.handler .keys = (.normal (some b.keys),h) := by
  dsimp only [hooks]
  rw [ite_eq_left (rfl : b.handler = b.handler),defn]
  rfl

theorem keys_call (defn : b.traps.keys = some body) (h) :
    (hooks b).keys h b.keys b.handler b.target = KeysTrap.run h body := by
  dsimp only [hooks]
  rw [ite_eq_left (show b.keys = b.keys ∧ b.handler = b.handler ∧
    b.target = b.target from ⟨rfl,rfl,rfl⟩),defn]

theorem accepted_keys (defn : b.traps.keys = some body)
    (hit : Runs machine (port b (.keys b.proxy)) h (.normal ks) t) :
    Supplied h body ks t ∧ ∃ o, t.node b.target = some o ∧ honorsKeys o ks = true := by
  have step : Objects.Proxies.keys (hooks b) h b.proxy = some (.normal ks,t) :=
    (TransferVM.request (handles b)).mp hit
  rw [Objects.Proxies.keys] at step
  have base := valid_target step
  rw [Objects.Proxies.trapped_after_lookup (linked b h) base (selected defn h),keys_call defn] at step
  cases ran : KeysTrap.run h body with
  | mk result live =>
    rw [ran] at step
    cases result with
    | normal vals =>
      cases node : live.node b.target with
      | none =>
        dsimp only [Objects.Proxies.validate,Objects.Outcome.bind] at step
        rw [node] at step
        cases step
      | some o =>
        rw [Objects.Proxies.validate_normal node] at step
        cases ok : honorsKeys o vals <;> rw [ok] at step <;> cases step
        exact ⟨supplied ran,_,node,ok⟩
    | _ => cases step

def Snapshot (b : Binding) (h : Realm) (i : ObjectId)
    (out : TransferVM.Report Store) :=
  ∀ body v, b.traps.keys = some body → b.traps.own = some .record → out.result = .normal v →
    ∃ ks live o, Runs machine (port b (.keys b.proxy)) h (.normal ks) live ∧
      Supplied h body ks live ∧ live.node b.target = some o ∧ honorsKeys o ks = true ∧
      out.events = .keys b.proxy (.normal ks) :: ks.map (event b) ∧ v = .object i ∧
      out.heap = logged live ks ∧ out.heap.nodes = live.nodes ∧
      out.heap.extra.log = h.extra.log.map (fun prior => prior ++ ks) ∧
      out.heap.extra.count = live.extra.count

theorem snapshot {out}
    (tr : TransferVM.History (port b) (methods b) h (.object i) [.object b.proxy] out) :
    Snapshot b h i out := by
  intro body v defn recd reply
  obtain ⟨result,t,es⟩ := out
  dsimp only at reply ⊢
  cases reply
  obtain ⟨ks,live,hit,events,rfl,value⟩ := normal recd tr.1
  obtain ⟨got,o,node,valid⟩ := accepted_keys defn hit
  refine ⟨_,_,_,hit,got,node,valid,events,value,rfl,rfl,?_,rfl⟩
  obtain ⟨_,_,_,_,_,same,_⟩ := got
  dsimp only [logged]
  rw [same]

end JsProof.JSCert.Registered.ProxyCopy
