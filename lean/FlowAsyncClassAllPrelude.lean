import FlowAsyncClassAllPhases

/-! The parent starts with a fresh ledger and an optional await-return
    job. At the inspection boundary the whole return value and the
    appropriate post-call heap have been recovered. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncClassAllComposition
open Values Classes
open Classes.PrivateGenerator (Table)
open AsyncClassAll (Flavor Argument Work Batch Ledger Machine)
open Flow (Runs)

open AsyncElements (Return)
variable {m : System} {s : Machine}

def outsideRecord (q : Outside) (op : AsyncElements.Ledger → Option AsyncElements.Ledger)
    (next : Outside → Code Unit) : Code Unit :=
  demand (op q.ledger) fun ledger => deliverOuter {q with ledger} next

def outsideAlloc (q : Outside) (next : Outside → Code Unit) : Code Unit :=
  deliverOuter {q with ledger := q.ledger.alloc} next

def launchOuter (gen : Bool) (r : Return) (k : Outside → Code Unit) : Code Unit :=
  let subscribe := fun q =>
    outsideRecord q (fun p => p.subscribe 0 .inspect) fun inspected =>
      outsideRecord inspected (fun p => p.subscribe 1 .report) fun ready =>
        if gen then advanceOuter ready .awaitReturn k else k ready
  deliverOuter ⟨{},{heap := r.now},{heap := r.whenReady},none,false⟩ fun empty =>
    outsideAlloc empty fun first =>
      outsideAlloc first fun second =>
        outsideAlloc second fun q =>
          let result := Async.Outcome.fulfilled (.scalar r.value)
          if gen then
            let id := q.ledger.fresh
            outsideAlloc q fun allocated =>
              outsideRecord allocated (fun p => p.settle id result) fun settled =>
                outsideRecord settled (fun p => p.subscribe id .awaitReturn) subscribe
          else outsideRecord q (fun p => p.settle 0 result) subscribe

def pending (gen : Bool) (r : Return) : Outside :=
  let h : Batch := {heap := r.now}
  let first := (AsyncElements.launch gen r.value h {heap := r.whenReady}).getD
    ⟨{},h,h,none,false⟩
  if gen then (AsyncElements.advance quiet first .awaitReturn).getD first else first

theorem pending_ready (gen : Bool) (r : Return) :
    let q := pending gen r
    ∃ payload, q.ledger.queue = [(.inspect,payload)] ∧
      AsyncElements.operand q.iterator payload = some r.value ∧
      q.heap.heap = (if gen then r.whenReady else r.now) ∧
      {q with ledger := {q.ledger with queue := []}} = AsyncClassAll.during gen r := by
  cases gen <;> exact ⟨_,rfl,rfl,rfl,rfl⟩

theorem launchOuter_exact (gen : Bool) (r : Return) {k : Outside → Code Unit}
    {out : Option Machine}
    (next : Done m (k (pending gen r)) {s with outside := some (pending gen r)} out) :
    Done m (launchOuter gen r k) s out := by
  cases gen
  · iterate 7 apply Goes.hold
    exact next
  · iterate 9 apply Goes.hold
    apply Goes.hold
    apply Goes.hold
    exact next

end JsProof.Test262.AsyncClassAllComposition
