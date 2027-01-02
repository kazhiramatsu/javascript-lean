import JModelAssignArraySnapshot

/-! When the source is the registered proxy, the accepted list is
exactly the trap's list. An ordinary source instead uses OwnPropertyKeys
on the source itself. No later Get can reorder this snapshot. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayTransfer
open Objects (Heap Object ObjectId Descriptor Key)
open Objects.Assign (program lengthKey indexKey)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist runs_iff)
open Flow.Linear.Commands (receipt exact_run)
open Flow.PropertyTransfer (Handler Handles)
open Test262.ArrayAssignments (V Realm isArray named methods)
variable {i : ObjectId} {h u t : Realm} {k : Key} {v : V}
open Test262.ArrayAssignments (hooks Proxy)
open Objects.Proxies (honorsKeys)

def Issued (h : Realm) (i : ObjectId) (ks : List Key) :=
  (∃ o, h.node i = some o ∧ ks = o.ownKeys) ∨
  ∃ (b : Proxy) (o : Object), h.extra.binding = some b ∧ i = b.proxy ∧ b.target ≠ b.proxy ∧
    h.node b.target = some o ∧ honorsKeys o b.keys = true ∧ ks = b.keys

theorem issued {ks} (hit : methods.keys h i = some (.normal ks,t)) : h = t ∧ Issued h i ks := by
  have eq : Objects.Proxies.keys hooks h i = _ := hit
  rw [Objects.Proxies.keys] at eq
  rcases dispatch_normal eq with dir | ⟨b,link,base,ne,⟨_,used⟩|⟨bad,_⟩⟩
  · cases node : h.node i <;> rw [node] at dir <;> cases dir
    exact ⟨rfl,.inl ⟨_,node,rfl⟩⟩
  · dsimp only [hooks] at used
    rw [link] at used
    dsimp only at used
    rw [ite_eq_left (show b.handler = b.handler ∧ b.method = b.method ∧
      b.target = b.target from ⟨rfl,rfl,rfl⟩)] at used
    change (do
      let o ← h.node b.target
      Objects.Proxies.checked (honorsKeys o b.keys) h b.keys) = _ at used
    cases node : h.node b.target with
    | none => rw [node] at used; cases used
    | some o =>
      rw [node] at used
      dsimp only [Option.bind_eq_bind,Option.bind_some] at used
      cases valid : honorsKeys o b.keys <;> rw [valid] at used <;> cases used
      exact ⟨rfl,.inr ⟨b,o,link,base,ne,node,valid,rfl⟩⟩
  · exact False.elim (bad rfl)

theorem proxy_keys {b : Proxy} {o}
    (registered : h.extra.binding = some b) (ne : b.target ≠ b.proxy)
    (node : h.node b.target = some o) (valid : honorsKeys o b.keys = true) :
    Runs machine (port (.keys b.proxy)) h (.normal b.keys) h := by
  rw [TransferVM.request handles]
  change Objects.Proxies.keys hooks h b.proxy = _
  dsimp only [Objects.Proxies.keys, Objects.Proxies.dispatch, hooks]
  rw [registered]
  dsimp only
  rw [ite_eq_left (rfl : b.proxy = b.proxy)]
  dsimp only
  rw [ite_eq_right ne,ite_eq_left (rfl : b.handler = b.handler)]
  dsimp only [Objects.Outcome.bind]
  rw [registered]
  dsimp only
  rw [ite_eq_left (show b.handler = b.handler ∧ b.method = b.method ∧
    b.target = b.target from ⟨rfl,rfl,rfl⟩)]
  change (do
    let o ← h.node b.target
    Objects.Proxies.checked (honorsKeys o b.keys) h b.keys) = _
  rw [node]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [valid]
  rfl

end JsProof.JSCert.Registered.ArrayTransfer
