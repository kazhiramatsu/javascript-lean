import JModelAssignProxyKeys

/-! Method identity, handler and target are checked before calling a
trap. The descriptor recorder appends the current key and reports
absence. This report remains subject to the proxy invariant checks. -/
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

def own (k : Key) : OwnTrap → Result Report
  | .raise => raise
  | .missing => .done (.normal .missing)
  | .record => .read fun h =>
    match h.extra.log with
    | none => invalid
    | some prior => .write {h with extra := {h.extra with log := some (prior ++ [k])}}
        (.done (.normal .missing))

theorem own_effect (k x h) : effect (own k x) h = some (OwnTrap.run h k x) := by
  cases x with
  | record => rw [own,effect,OwnTrap.run]; cases h.extra.log <;> rfl
  | _ => rfl

def keysTrap (b : Binding) (f id t : ObjectId) : Result (List Key) :=
  if f = b.keys ∧ id = b.handler ∧ t = b.target then
    match b.traps.keys with
    | some body => keys body
    | none => invalid
  else invalid

def ownTrap (b : Binding) (f id t : ObjectId) (k : Key) : Result Report :=
  if f = b.own ∧ id = b.handler ∧ t = b.target then
    match b.traps.own with
    | some body => own k body
    | none => invalid
  else invalid

theorem keys_dispatch (b f id t) :
    ProxyTransfer.Feeds (keysTrap b f id t) (fun h => (hooks b).keys h f id t) := by
  intro h out u
  rw [runs_iff]
  dsimp only [keysTrap,hooks]
  by_cases valid : f = b.keys ∧ id = b.handler ∧ t = b.target
  · rw [ite_eq_left valid,ite_eq_left valid]
    cases b.traps.keys with
    | none => rfl
    | some x => dsimp only; rw [keys_effect]
  · rw [ite_eq_right valid,ite_eq_right valid]; rfl

theorem own_dispatch (b f id t k) :
    ProxyTransfer.Feeds (ownTrap b f id t k) (fun h => (hooks b).own h f id t k) := by
  intro h out u
  rw [runs_iff]
  dsimp only [ownTrap,hooks]
  by_cases valid : f = b.own ∧ id = b.handler ∧ t = b.target
  · rw [ite_eq_left valid,ite_eq_left valid]
    cases b.traps.own with
    | none => rfl
    | some x => dsimp only; rw [own_effect]
  · rw [ite_eq_right valid,ite_eq_right valid]; rfl

def calls : Objects.Calls Store := fun _ _ _ h =>
  (.typeError,{h with extra := {h.extra with invalid := true}})

def bodies (b : Binding) : ProxyTransfer.Port Store :=
  {ProxyTransfer.callbacks (hooks b) calls with keys := keysTrap b, own := ownTrap b}

theorem models (b : Binding) : ProxyTransfer.Models (bodies b) (hooks b) calls :=
  {ProxyTransfer.implemented (hooks b) calls with keys := keys_dispatch b, own := own_dispatch b}

def port (b : Binding) : Flow.PropertyTransfer.Handler Store :=
  ProxyTransfer.handler (hooks b) (bodies b) Objects.Assign.noBox

theorem handles (b : Binding) : Flow.PropertyTransfer.Handles (methods b) (port b) :=
  ProxyTransfer.handles (models b) Objects.Assign.noBox

end JsProof.JSCert.Registered.ProxyCopy
