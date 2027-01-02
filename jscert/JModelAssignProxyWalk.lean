import JModelAssignProxyRecord

/-! A recorder visits every key in snapshot order and never copies
a value. This statement covers arbitrary prior logs and symbol keys.
It follows by inverting the successful executions of the residual
program after each own-property request. -/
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

open Objects.Assign (Plan each copyKey)
open Flow.PropertyTransfer (Execution)
variable {ks : List Key} {es : List Event} {v : Objects.Value}

def pending (i : ObjectId) (b : Binding) (ks : List Key) : Plan Objects.Value :=
  ((each (copyKey i b.proxy) ks).bind (fun _ => .done ())).bind (fun _ => .done (.object i))

theorem entry (i b) :
    program (.object i) [.object b.proxy] = .step (.keys b.proxy) (pending i b) := rfl

theorem logged_zero (h) : logged h [] = h := by
  rw [logged]
  have same : h.extra.log.map (fun xs => xs ++ []) = h.extra.log := by
    cases h.extra.log with
    | none => rfl
    | some xs => rw [Option.map_some,List.append_nil]
  rw [same]

theorem append (h a b) : logged (logged h a) b = logged h (a ++ b) := by
  dsimp only [logged]
  cases h.extra.log with
  | none => rfl
  | some xs => dsimp only [Option.map_some]; rw [List.append_assoc]

def event (b : Binding) (k : Key) := Event.own b.proxy k (.normal none)

theorem seen_event {r : Objects.Assign.Request A} {f : A → Plan Objects.Value} {tr}
    (act : Execution (port b) h (.step r f) tr) : tr.events ≠ [] := by
  rw [Flow.PropertyTransfer.execution_iff (handles b)] at act
  cases act <;> intro eq <;> cases eq

theorem visits (sel : b.traps.own = some .record)
    (seen : Execution (port b) h (pending i b ks) ⟨.normal v,t,es⟩) :
    es = ks.map (event b) ∧ t = logged h ks ∧ v = .object i := by
  induction ks generalizing h es with
  | nil =>
    change Execution _ _ (.done (Objects.Value.object i)) _ at seen
    rw [Flow.PropertyTransfer.execution_iff (handles b)] at seen
    cases seen
    exact ⟨rfl,(logged_zero _).symm,rfl⟩
  | cons k ks ih =>
    cases es with
    | nil =>
      rw [pending,each,copyKey,Plan.bind,Plan.bind] at seen
      exact False.elim (seen_event seen rfl)
    | cons e es =>
      rw [pending,each,copyKey,Plan.bind,Plan.bind] at seen
      obtain ⟨reply,u,hit,order,last⟩ := (TransferVM.continuation (handles b)).mp seen
      cases reply with
      | normal d =>
        obtain ⟨rfl,rfl,_⟩ := recorded sel hit
        obtain ⟨rfl,eq,rfl⟩ := ih last
        exact ⟨by rw [order]; rfl,eq.trans (append ..),rfl⟩
      | _ => cases last.1

theorem normal (sel : b.traps.own = some .record)
    (done : Execution (port b) h (program (.object i) [.object b.proxy]) ⟨.normal v,t,es⟩) :
    ∃ ks live, Runs machine (port b (.keys b.proxy)) h (.normal ks) live ∧
      es = .keys b.proxy (.normal ks) :: ks.map (event b) ∧ t = logged live ks ∧ v = .object i := by
  rw [entry] at done
  cases es with
  | nil => exact False.elim (seen_event done rfl)
  | cons e es =>
    obtain ⟨reply,live,hit,order,last⟩ := (TransferVM.continuation (handles b)).mp done
    cases reply with
    | normal ks =>
      obtain ⟨rfl,eq,id⟩ := visits sel last
      exact ⟨_,_,hit,by rw [order]; rfl,eq,id⟩
    | _ => cases last.1

end JsProof.JSCert.Registered.ProxyCopy
