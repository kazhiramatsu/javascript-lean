import FlowAsyncClassAllBegin

/-! A delegated call reads exactly the singleton's own index zero
    while executing. The unwrap and yield reactions use distinct boxes.
    Suspension happens after the iterator result has been produced. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncClassAllComposition
open Values Classes
open Classes.PrivateGenerator (Table)
open AsyncClassAll (Flavor Argument Work Batch Ledger Machine)
open Flow (Runs)

open AsyncClassAll (Pending)
variable {b : Batch}

def forward (target : Nat) (x : Datum) : BCode Unit :=
  record (fun p => p.settle target (.fulfilled (.scalar x))) (.done ())

def first (p : Pending) (target : Nat) : BCode Unit :=
  .read fun b => demand (p.read b.heap) fun x =>
    let adapter := b.ledger.fresh
    allocate <| awaited (.scalar x) (.unwrap p adapter) <|
      record (fun s => s.subscribe adapter (.delegate p target)) (.done ())

def unwrap (p : Pending) (target : Nat) (x : Datum) : BCode Unit :=
  record (fun s => s.settle target (.fulfilled (.object p.inner))) <|
    .read fun b => .write {b with boxes := (p.inner,x)::b.boxes} (.done ())

def yieldResult (p : Pending) (target : Nat) : BCode Unit :=
  .read fun b =>
    match Generators.status b.heap p.iterator with
    | some .executing =>
      demand (Classes.lookup p.inner b.boxes) fun x =>
        record (fun s => s.settle target (.fulfilled (.object p.yieldBox))) <|
          .read fun u => .write {u with heap := p.suspend u.heap} <|
            .read fun v => .write {v with boxes := (p.yieldBox,x)::v.boxes} (.done ())
    | _ => .blocked "delegate is not running"

theorem forward_exact (target : Nat) (x : Datum) :
    Updates (forward target x) b (b.forward target x) := by
  rw [Batch.forward]
  apply Goes.record
  exact fun _ => Goes.done

theorem first_exact (p : Pending) (target : Nat) :
    Updates (first p target) b (b.first p target) := by
  rw [Batch.first]
  apply Goes.read
  apply Goes.demand
  intro x
  apply Goes.allocate
  apply Goes.awaited
  intro ready
  apply Goes.record
  exact fun _ => Goes.done

theorem unwrap_exact (p : Pending) (target : Nat) (x : Datum) :
    Updates (unwrap p target x) b (b.unwrapped p target x) := by
  rw [Batch.unwrapped]
  apply Goes.record
  exact fun _ => Goes.read Goes.stop

theorem yield_exact (p : Pending) (target : Nat) :
    Updates (yieldResult p target) b (b.yielded p target) := by
  rw [Batch.yielded]
  apply Goes.read
  cases h : Generators.status b.heap p.iterator with
  | none => exact Goes.blocked
  | some state =>
    cases state <;> try exact Goes.blocked
    apply Goes.demand
    intro x
    apply Goes.record
    intro ledger
    exact Goes.read (Goes.write (Goes.read Goes.stop))

theorem delegated_index {p : Pending} {target : Nat} {after : Batch}
    (ok : Runs batchVM (first p target) b () after) :
    Generators.status b.heap p.iterator = some .executing ∧
    ∃ x, ∀ call, Objects.Get call b.heap p.array (Objects.Assign.indexKey 0) (.object p.array) 1
      (.normal (.primitive x),b.heap) := by
  have done := (first_exact _ _).mp ok
  unfold Batch.first at done
  obtain ⟨v,read,_⟩ := AsyncElements.bindSome done
  obtain ⟨running,own⟩ := AsyncClassAll.Pending.read_own read
  exact ⟨running,v,own⟩

theorem suspended {p : Pending} {target : Nat} {after : Batch}
    (ok : Runs batchVM (yieldResult p target) b () after) :
    after.heap = p.suspend b.heap ∧
    (∀ i, after.heap.node i = b.heap.node i) ∧
    (∀ address, findSlot after.heap address = findSlot b.heap address) := by
  have done := (yield_exact _ _).mp ok
  unfold Batch.yielded at done
  cases h : Generators.status b.heap p.iterator with
  | none => rw [h] at done; cases done
  | some state =>
    rw [h] at done
    cases state <;> try cases done
    obtain ⟨_,_,done⟩ := AsyncElements.bindSome done
    obtain ⟨_,_,done⟩ := AsyncElements.bindSome done
    cases done
    exact ⟨rfl,(p.yielded b.heap).2⟩

end JsProof.Test262.AsyncClassAllComposition
