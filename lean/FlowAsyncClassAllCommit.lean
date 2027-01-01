import FlowAsyncClassAllForward

/-! Each resolve-element callback observes a yielded value, fills its
    own slot, checks whether the aggregate is ready and settles its own
    discarded result. Duplicate invocations leave a retired slot alone. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncClassAllComposition
open Values Classes
open Classes.PrivateGenerator (Table)
open AsyncClassAll (Flavor Argument Work Batch Ledger Machine)
open Flow (Runs)

open AsyncClassAll (Slots vacant cell fill undef)
variable {b : Batch}

def aggregate (first : Bool) (slots : Slots) (k : BCode Unit) : BCode Unit :=
  if first && vacant slots == 0 then
    record (fun p => p.settle 0 (.fulfilled (.object 3))) k
  else k

theorem Goes.aggregate (first : Bool) (slots : Slots) {k : BCode Unit}
    {f : Ledger → Option Batch} (ok : ∀ p, Updates k (b.store p) (f p)) :
    Updates (aggregate first slots k) b (AsyncClassAll.aggregate b.ledger first slots >>= f) := by
  unfold AsyncClassAllComposition.aggregate AsyncClassAll.aggregate
  split
  · apply Goes.record
    exact ok
  · exact ok _

def commit (i sink : Nat) (x : Datum) : BCode Unit :=
  .read fun b => demand (fill x i b.slots) fun (fresh,slots) =>
    .write {b with slots} <| aggregate fresh slots <|
      record (fun p => p.settle sink undef) (.done ())

def collect (i sink : Nat) : Async.Outcome → BCode Unit
  | .fulfilled x => .read fun b => demand (b.observe x) (commit i sink)
  | _ => .blocked "unfulfilled input"

theorem commit_exact (i sink : Nat) (x : Datum) :
    Updates (commit i sink x) b (b.commit i sink x) := by
  rw [Batch.commit]
  apply Goes.read
  apply Goes.demand
  rintro ⟨fresh,slots⟩
  apply Goes.write
  apply Goes.aggregate
  intro p
  apply Goes.record
  exact fun _ => Goes.done

theorem collect_exact (i sink : Nat) (r : Async.Outcome) :
    Updates (collect i sink r) b (b.collect i sink r) := by
  cases r with
  | rejected => exact Goes.blocked
  | fulfilled =>
    rw [Batch.collect]
    apply Goes.read
    apply Goes.demand
    exact commit_exact i sink

theorem duplicate {i k : Nat} {old : Datum} {r : Async.Outcome}
    (done : cell i b.slots = some (some old))
    (retired : b.ledger.lookup k = some (.settled r)) (new : Datum) :
    Runs batchVM (commit i k new) b () b :=
  (commit_exact i k new).mpr (Batch.duplicate done retired new)

theorem last_fresh {i k : Nat} (openSlot : cell i b.slots = some none)
    (last : vacant b.slots = 1) (pending : b.ledger.lookup 0 = some (.pending [.compare]))
    (unused : b.ledger.lookup k = some (.pending [])) (distinct : k ≠ 0) (x : Datum) :
    ∃ after, Runs batchVM (commit i k x) b () after ∧ vacant after.slots = 0 ∧
      cell i after.slots = some (some x) ∧
      after.ledger.lookup 0 = some (.settled (.fulfilled (.object 3))) ∧
      after.ledger.queue = b.ledger.queue ++ [(.compare,.fulfilled (.object 3))] := by
  obtain ⟨after,done,post⟩ := Batch.last_fresh openSlot last pending unused distinct x
  exact ⟨after,(commit_exact _ _ _).mpr done,post⟩

end JsProof.Test262.AsyncClassAllComposition
