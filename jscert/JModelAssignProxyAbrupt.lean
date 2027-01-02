import JModelAssignProxyOrder

/-! A throwing keys trap prevents all descriptor reads. A throwing
descriptor trap on a nonempty snapshot preserves the exact heap from
the keys callback and raises on the first key only. -/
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
open Flow.PropertyTransfer (Execution)
variable {ks : List Key}

def raised (h : Realm) : Realm :=
  let (id,t) := h.allocate {}
  {t with extra := {t.extra with errors := id::t.extra.errors}}

def error (h : Realm) := Objects.Value.object h.nodes.length

theorem allocation (h : Realm) :
    h.node h.nodes.length = none ∧ (raised h).node h.nodes.length = some {} ∧
    (raised h).extra.errors = h.nodes.length :: h.extra.errors ∧
    (raised h).extra.log = h.extra.log ∧ (raised h).extra.count = h.extra.count :=
  ⟨h.allocate_fresh {},h.node_allocate {},rfl,rfl,rfl⟩

theorem base (ne : b.target ≠ b.proxy) (h) : (hooks b).link h b.target = .ordinary :=
  ite_eq_right ne

theorem no_keys (ne : b.target ≠ b.proxy) (body : b.traps.keys = some .raise) (h i) :
    Execution (port b) h (program (.object i) [.object b.proxy])
      ⟨.throwValue (error h),raised h,[.keys b.proxy (.throwValue (error h))]⟩ := by
  rw [entry]
  apply (TransferVM.continuation (handles b)).mpr
  refine ⟨.throwValue (error h),raised h,?_,rfl,rfl,rfl,rfl⟩
  rw [TransferVM.request (handles b)]
  change Objects.Proxies.keys (hooks b) h b.proxy = _
  rw [Objects.Proxies.keys,Objects.Proxies.trapped_after_lookup (linked b h) (base ne h)
    (selected body h),keys_call body]
  rfl

theorem first_abrupt (ne : b.target ≠ b.proxy) (body : b.traps.own = some .raise)
    (hit : Runs machine (port b (.keys b.proxy)) h (.normal (k::ks)) u) (i) :
    Execution (port b) h (program (.object i) [.object b.proxy])
      ⟨.throwValue (error u),raised u,
        [.keys b.proxy (.normal (k::ks)),.own b.proxy k (.throwValue (error u))]⟩ := by
  rw [entry]
  apply (TransferVM.continuation (handles b)).mpr
  refine ⟨_,_,hit,rfl,?_⟩
  dsimp only [TransferVM.Continue,pending,Objects.Assign.each,Objects.Assign.copyKey,
    Objects.Assign.Plan.bind]
  apply (TransferVM.continuation (handles b)).mpr
  refine ⟨.throwValue (error u),raised u,?_,rfl,rfl,rfl,rfl⟩
  rw [TransferVM.request (handles b)]
  change Objects.Proxies.own (hooks b) u b.proxy k = _
  exact Objects.Proxies.own_thrown (linked b u) (base ne u)
    (chosen body u) (own_call body u k)

def ExactThrows (b : Binding) (h : Realm) (out : TransferVM.Report Store) :=
  (b.traps.keys = some .raise →
    out = ⟨.throwValue (error h),raised h,[.keys b.proxy (.throwValue (error h))]⟩) ∧
  ∀ k ks u, b.traps.own = some .raise →
    Runs machine (port b (.keys b.proxy)) h (.normal (k::ks)) u →
    out = ⟨.throwValue (error u),raised u,
        [.keys b.proxy (.normal (k::ks)),.own b.proxy k (.throwValue (error u))]⟩

theorem exact_throws {out}
    (seen : TransferVM.History (port b) (methods b) h (.object i) [.object b.proxy] out) :
    ExactThrows b h out := by
  have ran := (TransferVM.history (handles b)).mp seen
  have ne : b.target ≠ b.proxy := by
    have start := ran.run
    rw [entry,Objects.Assign.Plan.run] at start
    intro same
    have absent : Objects.Proxies.keys (hooks b) h b.proxy = none := by
      rw [Objects.Proxies.keys,Objects.Proxies.dispatch,linked]
      dsimp only
      rw [same,linked]
    have impossible : (Objects.Assign.Request.keys b.proxy).invoke (methods b) h = none := absent
    rw [impossible] at start
    cases start
  exact ⟨fun body => ran.deterministic ((Flow.PropertyTransfer.assign_iff (handles b)).mp
    (no_keys ne body h i)),fun _ _ _ body hit =>
      ran.deterministic ((Flow.PropertyTransfer.assign_iff (handles b)).mp
        (first_abrupt ne body hit i))⟩

end JsProof.JSCert.Registered.ProxyCopy
