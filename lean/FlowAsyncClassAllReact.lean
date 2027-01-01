import FlowAsyncClassAllPrelude

/-! Inspection starts the private calls on the parent result heap.
    The first child reactions are already present when the adopted
    promise posts its thenable job to the shared FIFO. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncClassAllComposition
open Values Classes
open Classes.PrivateGenerator (Table)
open AsyncClassAll (Flavor Argument Work Batch Ledger Machine)
open Flow (Runs)

open AsyncElements (Return undef)
variable {m : System} {s : Machine} {p : AsyncClassAll.Program}

def adopt (q : Outside) : Code Unit :=
  .read fun s =>
    let id := q.ledger.fresh
    outsideAlloc {q with heap := s.active} fun allocated =>
      outsideRecord allocated (fun l => l.settle id undef) fun settled =>
        deliverOuter {settled with ledger := AsyncElements.defer settled.ledger id} attach

def joined (q : Outside) (b : Batch) : Option Machine :=
  AsyncElements.beginAdoption q b >>= fun started => AsyncClassAll.attach started.heap started

theorem adopt_exact (q : Outside) : Done m (adopt q) s (joined q s.active) := by
  rw [joined,AsyncElements.beginAdoption,nested]
  apply Goes.read
  apply Goes.hold
  apply Goes.demand
  intro ledger
  apply Goes.hold
  apply Goes.hold
  exact attach_exact _

def inspect (p : AsyncClassAll.Program) (table : Table) (expected : Datum) (q : Outside) :
    Code Unit :=
  match q.ledger.queue with
  | [(.inspect,payload)] =>
    let cleared := {q with ledger := {q.ledger with queue := []}}
    demand (AsyncElements.operand q.iterator payload) fun v =>
      check (Harness.same v expected) <|
        .write ⟨q.heap,some cleared⟩ <|
          (active.lift id (begin p.kind table p.requests)).bind fun _ => adopt cleared
  | _ => .blocked "expected inspection after return"

def react (p : AsyncClassAll.Program) (table : Table) (gen : Bool) (expected : Datum)
    (r : Return) : Code Unit :=
  launchOuter gen r (inspect p table expected)

theorem react_exact (fit : active.Fits batchVM m) (table : Table) (gen : Bool) (expected : Datum)
    (r : Return) : Done m (react p table gen expected r) s (p.react table gen expected r) := by
  have eq : p.react table gen expected r =
      ((p.assertions table expected r.value {heap := if gen then r.whenReady else r.now} >>=
        AsyncElements.beginAdoption (AsyncClassAll.during gen r)) >>= fun started =>
          AsyncClassAll.attach started.heap started) := by
    cases gen <;> rfl
  obtain ⟨payload,head,value,heap,clear⟩ := pending_ready gen r
  apply launchOuter_exact
  rw [inspect,head]
  dsimp only
  rw [value,eq,nested,AsyncClassAll.Program.assertions,nested]
  apply Goes.check
  apply Goes.write
  rw [← heap]
  apply Goes.batchCall fit (begin_exact _ _ _)
  intro child
  rw [← clear]
  exact adopt_exact _

end JsProof.Test262.AsyncClassAllComposition
