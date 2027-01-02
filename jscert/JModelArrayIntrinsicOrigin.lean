import JModelArrayIntrinsicProxy

/-!
A join read that returns normally but leaves this proxy revoked
must actually have traversed a live handler and forwarded its trap.
These inversions require no hypothesis about the selected trap.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayIntrinsicVM
open Objects Test262
open GeneratorMeta (V key)
open Test262.ObjectTag (World callback link call)
open Test262.ArrayIntrinsic (hooks)
variable {h t u : World} {i handler f target : ObjectId} {k : Key} {v : V}

theorem lookup_frame {selected : Option ObjectId}
    (ok : ObjectTag.trap h handler .read = (.normal selected,t)) :
    ∀ j, link t j = link h j := by
  rw [ObjectTag.trap] at ok
  cases got : Objects.get call h handler (key "get") (.object handler) h.nodes.length with
  | none => rw [got] at ok; cases ok
  | some reply =>
    rw [got] at ok
    obtain ⟨status,w⟩ := reply
    cases status with
    | normal value =>
      have stable := (frame (Objects.get_iff.mpr got)).2
      cases value with
      | primitive d => cases d <;> cases ok <;> exact stable
      | object fn =>
        dsimp only at ok
        cases c : ObjectTag.callable w fn <;> rw [c] at ok <;> cases ok
        exact stable
      | symbol => cases ok
    | _ => cases ok

theorem validated
    (passed : Proxies.validate target (hooks.read h f handler target k (.object i))
      (fun o value => Proxies.honorsRead value (o.own k)) = some (.normal v,t)) :
    Run (forward f handler target k (.object i)) h (.normal v,t) ∧
      ∃ o, t.node target = some o ∧ Proxies.honorsRead v (o.own k) = true := by
  change Proxies.validate target
    ((ArrayIntrinsic.forward h f handler target k (.object i)).getD (ObjectTag.invalid h))
    _ = _ at passed
  cases result : ArrayIntrinsic.forward h f handler target k (.object i) with
  | none => rw [result] at passed;cases passed
  | some reply =>
    rw [result] at passed
    obtain ⟨r,s⟩ := reply
    cases r with
    | normal value =>
      obtain ⟨o,present,checked⟩ := GeneratorMeta.unpack passed
      cases valid : Proxies.honorsRead value (o.own k) with
      | false =>
        change Proxies.checked (Proxies.honorsRead value (o.own k)) s value = _ at checked
        rw [valid] at checked;cases checked
      | true =>
        change Proxies.checked (Proxies.honorsRead value (o.own k)) s value = _ at checked
        rw [valid] at checked
        cases checked
        exact ⟨run_iff.mpr ((forward_effect ..).trans result),o,present,valid⟩
    | _ => cases passed

theorem origin (read : Run (access i k (.object i)) h (.normal v,t))
    (dead : link t i = .revoked) :
    ∃ target handler f u o,
      link h i = .live target handler ∧ link h target = .ordinary ∧
      ObjectTag.trap h handler .read = (.normal (some f),u) ∧
      link u i = .live target handler ∧
      Run (forward f handler target k (.object i)) u (.normal v,t) ∧
      t.node target = some o ∧ Proxies.honorsRead v (o.own k) = true := by
  have route : Proxies.get hooks call h i k (.object i) = some (.normal v,t) := access_iff.mp read
  rw [Proxies.get,Proxies.dispatch] at route
  cases first : hooks.link h i with
  | revoked => rw [first] at route; cases route
  | ordinary =>
    rw [first] at route
    have stable := (frame (Objects.get_iff.mpr route)).2 i
    rw [stable] at dead
    cases first.symm.trans dead
  | live target handler =>
    rw [first] at route
    dsimp only at route
    cases base : hooks.link h target with
    | ordinary =>
      rw [base] at route
      dsimp only at route
      cases trap : hooks.lookup h handler .read with
      | mk status u =>
        rw [trap] at route
        cases status with
        | normal selected =>
          have same := (lookup_frame trap i).trans first
          cases selected with
          | none =>
            have stable := (frame (Objects.get_iff.mpr route)).2 i
            cases (stable.trans same).symm.trans dead
          | some f =>
            obtain ⟨ran,o,node,guard⟩ := validated route
            exact ⟨target,handler,f,u,o,first,base,trap,same,ran,node,guard⟩
        | _ => cases route
    | _ => rw [base] at route; cases route

end JsProof.JSCert.Registered.ArrayIntrinsicVM
