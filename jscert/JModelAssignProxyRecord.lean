import JModelAssignProxyTraps

/-! Invert the report of a recording getOwnPropertyDescriptor trap
on a real call. Only a missing descriptor can be reported, only after
the log grows, and only if the target allows the omission. -/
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

open Objects.Proxies (Link honorsOwn)

theorem linked (b : Binding) (h) :
    (hooks b).link h b.proxy = .live b.target b.handler :=
  ite_eq_left rfl

theorem valid_target {op plain trapped someOut}
    (hit : Objects.Proxies.dispatch (hooks b) op (A:=A) plain trapped h b.proxy = some someOut) :
    (hooks b).link h b.target = .ordinary := by
  rw [Objects.Proxies.dispatch,linked] at hit
  dsimp only at hit
  cases shape : (hooks b).link h b.target with
  | ordinary => rfl
  | _ => rw [shape] at hit; cases hit

theorem chosen {body} (selected : b.traps.own = some body) (h) :
    (hooks b).lookup h b.handler .own = (.normal (some b.own),h) := by
  dsimp only [hooks]
  rw [ite_eq_left (rfl : b.handler = b.handler),selected]
  rfl

theorem own_call {body} (selected : b.traps.own = some body) (h k) :
    (hooks b).own h b.own b.handler b.target k = OwnTrap.run h k body := by
  dsimp only [hooks]
  rw [ite_eq_left (show b.own = b.own ∧ b.handler = b.handler ∧
    b.target = b.target from ⟨rfl,rfl,rfl⟩),selected]

def logged (h : Realm) (ks : List Key) : Realm :=
  {h with extra := {h.extra with log := h.extra.log.map (fun prior => prior ++ ks)}}

theorem recorded {d}
    (selected : b.traps.own = some .record)
    (run : Runs machine (port b (.own b.proxy k)) h (.normal d) t) :
    d = none ∧ t = logged h [k] ∧
    ∃ prior o, h.extra.log = some prior ∧ h.node b.target = some o ∧ honorsOwn o k none = true := by
  have step : Objects.Proxies.own (hooks b) h b.proxy k = some (.normal d,t) :=
    (TransferVM.request (handles b)).mp run
  rw [Objects.Proxies.own] at step
  have base := valid_target step
  rw [Objects.Proxies.trapped_after_lookup (linked b h) base (chosen selected h),
    own_call selected,OwnTrap.run] at step
  cases log : h.extra.log with
  | none => rw [log] at step; cases step
  | some prior =>
    rw [log] at step
    change (do
      let o ← h.node b.target
      Objects.Proxies.checked (honorsOwn o k none)
        {h with extra := {h.extra with log := some (prior ++ [k])}} none) = _ at step
    cases node : h.node b.target with
    | none => rw [node] at step; cases step
    | some o =>
      rw [node] at step
      dsimp only [Option.bind_eq_bind,Option.bind_some] at step
      cases ok : honorsOwn o k none <;> rw [ok] at step <;> cases step
      refine ⟨rfl,?_,prior,o,rfl,rfl,ok⟩
      rw [logged,log]; rfl

end JsProof.JSCert.Registered.ProxyCopy
