import JModelAsyncBrandLaunch

/-!
A resumed private brand lookup reads the stored object identity.
Each computed list of capability creations, settlements and subscriptions
is a VM series with a separate step for every operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.BrandCall
open Test262 AsyncRelationBrand Flow.Linear
open AsyncPrivateCall (Ledger Task)
open AsyncMachine (Ends)

def ledger : Cell AsyncRelationBrand.World Ledger :=
  ⟨fun s => s.tasks,fun s t => {s with tasks := t},
    fun _ _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩

theorem fold (orders : List Order) (s : Ledger) :
    orders.foldlM applyOrder s = issue s orders := by
  induction orders generalizing s with
  | nil => rfl
  | cons op rest ih =>
    rw [List.foldlM_cons,issue]
    rcases applyOrder s op with _ | t
    · rfl
    · exact ih t

def react (p : AsyncRelationBrand.Program) (j : Async.Job Task) :
    Code AsyncRelationBrand.World Unit :=
  .read fun s => fetch (plan p s.tasks.fresh s.data j) fun result =>
    AsyncBatch.install ledger applyOrder ⟨result.1,s.tasks⟩ result.2

theorem react_eq (p : AsyncRelationBrand.Program) (j : Async.Job Task) (s : AsyncRelationBrand.World) :
    effect (react p j) s = (AsyncRelationBrand.handle p s j).map (Prod.mk ()) := by
  rw [react,effect,Flow.Linear.lookup,AsyncRelationBrand.handle]
  rcases plan p s.tasks.fresh s.data j with _ | ⟨data,orders⟩
  · rfl
  dsimp only [Bind.bind,Option.bind]
  rw [AsyncBatch.install_eq,fold]
  change (issue s.tasks orders).map _ = _
  cases issue s.tasks orders <;> rfl

def processor (p : AsyncRelationBrand.Program) :
    LinearJobs.Processor AsyncRelationBrand.World (Async.Job Task) :=
  AsyncBatch.processor (engine p) (react p) (react_eq p)

variable {p : AsyncRelationBrand.Program} {s t : AsyncRelationBrand.World} {j : Async.Job Task}

theorem reactive : Ends (react p j) s () t ↔
    ∃ orders, plan p s.tasks.fresh s.data j = some (t.data,orders) ∧
      Ends (AsyncBatch.issue applyOrder orders) s.tasks () t.tasks := by
  rw [AsyncMachine.relation,runs_iff]
  refine ((processor p).job j s t).trans (dispatch.trans ?_)
  refine exists_congr fun _ => and_congr_right fun _ => ?_
  rw [AsyncBatch.issue_iff,fold]

theorem lookup {who : AsyncPrivateCall.Role} {target id : Nat}
    (step : Ends (react p (.unwrap who target,.fulfilled (.object id))) s () t) :
    ∃ b name, Classes.PrivateScope.Resolves "field"
        [RelationBrand.frame .field s.data.scope.owner] name ∧
      b = (Classes.findSlot s.data.scope.heap ⟨id,name.owner,"field"⟩).isSome ∧
      t.data = s.data ∧
      Ends (AsyncBatch.issue applyOrder [.settle target (.fulfilled (.scalar (.flag b)))])
        s.tasks () t.tasks := by
  obtain ⟨orders,command,run⟩ := reactive.mp step
  rw [plan] at command
  obtain ⟨b,read,step⟩ := AsyncEdge.bind_some command
  obtain ⟨name,resolves,answer⟩ := resumed.mp read
  change some (s.data,[Order.settle target (.fulfilled (.scalar (.flag b)))]) = _ at step
  obtain ⟨data,eq⟩ := Prod.mk.inj (Option.some.inj step)
  exact ⟨b,name,resolves,answer,data.symm,eq.symm ▸ run⟩

end JsProof.JSCert.Registered.BrandCall
