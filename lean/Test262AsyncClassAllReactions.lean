import Test262AsyncClassAllCalls
import Test262AsyncClassAllSlots

/-!
A private asynchronous call is evaluated before the next argument
expression. The corresponding await reactions are enqueued immediately.
The Promise.all element subscriptions are installed only after all
argument expressions have returned, before any reaction is allowed to run.

Reserve 0, 1, 2 for the aggregate and its two dependent promises. Their
fresh identities are not observable. Other numbers are minted by State.
Iterator result boxes, input arrays and the eventual result array have
disjoint tags. Only the value projection is admitted on yielded results.
-/
set_option backward.match.sparseCases false
set_option Elab.async false

namespace JsProof.Test262.AsyncClassAll
open Values Objects Classes Classes.PrivateGenerator
open AsyncElements (bindSome)

inductive Work where
  | privateReturn (target : Nat)
  | publicReturn (target : Nat)
  | argument (p : Pending) (target : Nat)
  | unwrap (p : Pending) (target : Nat)
  | delegate (p : Pending) (target : Nat)
  | resolveElement (position discarded : Nat)
  | compare | notify
  | outer (label : AsyncElements.Job)
  deriving Repr, DecidableEq

abbrev Ledger := Async.State Work

def Pending.input (p : Pending) := 4*p.array
def Pending.inner (p : Pending) := 4*p.array+1
def Pending.yieldBox (p : Pending) := 4*p.array+2

def awaited (s : Ledger) (x : Async.Value) (job : Work) : Option Ledger := do
  let ready ← s.alloc.settle s.fresh (.fulfilled x)
  ready.subscribe s.fresh job

def launchOne (s : Ledger) : Argument → Option (Nat × Ledger)
  | .simple x => do
    let privateId := s.fresh
    let publicId := s.alloc.fresh
    let s ← awaited s.alloc.alloc (.scalar x) (.privateReturn privateId)
    return (publicId,← s.subscribe privateId (.publicReturn publicId))
  | .delegated p => do
    let query := s.fresh
    let s ← awaited s.alloc (.object p.input) (.argument p query)
    return (query,s)

def arguments (kind : Flavor) (table : Table) (h : Store) (s : Ledger) :
    List Call → Option (List Nat × Store × Ledger)
  | [] => some ([],h,s)
  | req :: rest => do
    let (arg,now) ← issue kind req ⟨table,h⟩
    let (result,ready) ← launchOne s arg
    let (results,last,submitted) ← arguments kind table now ready rest
    return (result::results,last,submitted)

inductive Submitted (kind : Flavor) (table : Table) :
    Store → Ledger → List Call → List Nat → Store → Ledger → Prop
  | done {h s} : Submitted kind table h s [] [] h s
  | next {h s req rest arg now result ready results last submitted} :
    Issued kind req ⟨table,h⟩ arg now → launchOne s arg = some (result,ready) →
    Submitted kind table now ready rest results last submitted →
    Submitted kind table h s (req::rest) (result::results) last submitted

theorem submitted {kind table h s calls ids last pending}
    (ok : arguments kind table h s calls = some (ids,last,pending)) :
    Submitted kind table h s calls ids last pending := by
  induction calls generalizing h s ids with
  | nil => cases ok; exact .done
  | cons req rest ih =>
    rw [arguments] at ok
    obtain ⟨⟨arg,now⟩,got,ok⟩ := bindSome ok
    obtain ⟨⟨id,ready⟩,sent,ok⟩ := bindSome ok
    obtain ⟨⟨more,finished,scheduled⟩,later,ok⟩ := bindSome ok
    cases ok
    exact .next (issued got) sent (ih later)

theorem Submitted.count {kind table h s calls ids last pending}
    (ok : Submitted kind table h s calls ids last pending) : ids.length = calls.length := by
  induction ok with
  | done => rfl
  | next _ _ _ ih => exact congrArg Nat.succ ih

def subscribe (s : Ledger) (i : Nat) : List Nat → Option Ledger
  | [] => some s
  | result :: rest => do
    let next ← s.alloc.subscribe result (.resolveElement i s.fresh)
    subscribe next (i+1) rest

structure Batch where
  heap : Store
  ledger : Ledger := {}
  slots : Slots := []
  boxes : List (Nat × Datum) := []
  checked : Option Bool := none
  reported : Option Bool := none

def reserved : Ledger := ({} : Ledger).alloc.alloc.alloc

def begin (kind : Flavor) (table : Table) (calls : List Call) (h : Store) : Option Batch := do
  guard (!calls.isEmpty)
  let (ids,last,pending) ← arguments kind table h reserved calls
  let active ← subscribe pending 0 ids
  let active ← active.subscribe 0 .compare
  let active ← active.subscribe 1 .notify
  return {heap := last, ledger := active, slots := List.replicate ids.length none}

theorem begun {kind table calls h batch} (ok : begin kind table calls h = some batch) :
    ∃ ids pending registered observed,
      Submitted kind table h reserved calls ids batch.heap pending ∧
      ids.length = calls.length ∧ subscribe pending 0 ids = some registered ∧
      registered.subscribe 0 .compare = some observed ∧ observed.subscribe 1 .notify = some batch.ledger ∧
      vacant batch.slots = calls.length ∧ batch.checked = none ∧ batch.reported = none := by
  unfold begin at ok
  obtain ⟨_,ok⟩ := AsyncElements.guardSome ok
  obtain ⟨⟨ids,last,pending⟩,sent,ok⟩ := bindSome ok
  obtain ⟨registered,sub,ok⟩ := bindSome ok
  obtain ⟨observed,listen,ok⟩ := bindSome ok
  obtain ⟨final,report,ok⟩ := bindSome ok
  cases ok
  have order := submitted sent
  exact ⟨ids,pending,registered,observed,order,order.count,sub,listen,report,
    (initially _).trans order.count,rfl,rfl⟩

end JsProof.Test262.AsyncClassAll

/-!
The method path has private and public awaits. The generator path has
an argument await, AsyncFromSyncIteratorContinuation on the first element,
and the await of the iterator result in yield*. The latter forwards the
unwrapped value directly to AsyncGeneratorYield.

A false result comparison rejects the first derived promise. In the
nested client the local $DONE then throws a fresh Test262Error, rejecting
the unobserved terminal promise. This failure remains visible even if
the outer Script has already notified the host of success.
-/
set_option backward.match.sparseCases false
set_option Elab.async false

namespace JsProof.Test262.AsyncClassAll
open Values Classes

def undef := AsyncElements.undef

def Batch.store (b : Batch) (ledger : Ledger) : Batch := {b with ledger}

def Batch.forward (b : Batch) (target : Nat) (v : Datum) : Option Batch := do
  return b.store (← b.ledger.settle target (.fulfilled (.scalar v)))

def Batch.first (b : Batch) (p : Pending) (target : Nat) : Option Batch := do
  let x ← p.read b.heap
  let adapter := b.ledger.fresh
  let ready ← awaited b.ledger.alloc (.scalar x) (.unwrap p adapter)
  return b.store (← ready.subscribe adapter (.delegate p target))

def Batch.unwrapped (b : Batch) (p : Pending) (target : Nat) (v : Datum) : Option Batch := do
  let ledger ← b.ledger.settle target (.fulfilled (.object p.inner))
  return { b with ledger,boxes := (p.inner,v) :: b.boxes }

def Batch.yielded (b : Batch) (p : Pending) (target : Nat) : Option Batch := do
  let some .executing := Generators.status b.heap p.iterator | none
  let x ← Classes.lookup p.inner b.boxes
  let ledger ← b.ledger.settle target (.fulfilled (.object p.yieldBox))
  return {b with heap := p.suspend b.heap,ledger,boxes := (p.yieldBox,x) :: b.boxes}

def Batch.observe (b : Batch) : Async.Value → Option Datum
  | .scalar x => some x
  | .object id => Classes.lookup id b.boxes
  | _ => none

def aggregate (s : Ledger) (first : Bool) (slots : Slots) : Option Ledger :=
  if first && vacant slots == 0 then s.settle 0 (.fulfilled (.object 3))
  else some s

def Batch.commit (b : Batch) (position discarded : Nat) (x : Datum) : Option Batch := do
  let (first,slots) ← fill x position b.slots
  let s ← aggregate b.ledger first slots
  return { b with slots,ledger := ← s.settle discarded undef }

def Batch.compare (b : Batch) (expected : List Datum) : Option Batch := do
  guard b.checked.isNone
  let ok := matchesAll b.slots expected
  let ledger ← b.ledger.settle 1 (if ok then undef else .rejected (.testError 0))
  return { b with ledger,checked := some ok }

def Batch.notify (b : Batch) (nested ok : Bool) : Option Batch := do
  guard b.reported.isNone
  let result := if nested && !ok then Async.Outcome.rejected (.testError 1) else undef
  let ledger ← b.ledger.settle 2 result
  return { b with ledger,reported := some ok }

def Batch.audit (b : Batch) (expected : List Datum) : Async.Outcome → Option Batch
  | .fulfilled (.object 3) => b.compare expected
  | _ => none

def Batch.deliver (b : Batch) (nested : Bool) : Async.Outcome → Option Batch
  | .fulfilled (.scalar .undef) => b.notify nested true
  | .rejected (.testError 0) => b.notify nested false
  | _ => none

def Batch.collect (b : Batch) (i k : Nat) : Async.Outcome → Option Batch
  | .fulfilled value => do b.commit i k (← b.observe value)
  | _ => none

def perform (nested : Bool) (expected : List Datum) (b : Batch) :
    Work → Async.Outcome → Option Batch
  | .privateReturn target, .fulfilled (.scalar x)
  | .publicReturn target, .fulfilled (.scalar x) => b.forward target x
  | .argument p target, .fulfilled (.object id) =>
    if id == p.input then b.first p target else none
  | .unwrap p target, .fulfilled (.scalar x) => b.unwrapped p target x
  | .delegate p target, .fulfilled (.object id) =>
    if id == p.inner then b.yielded p target else none
  | .resolveElement i k, r => b.collect i k r
  | .compare, r => b.audit expected r
  | .notify, r => b.deliver nested r
  | _, _ => none

theorem Batch.commit_frame {b after : Batch} {i k : Nat} {v : Datum}
    (ran : b.commit i k v = some after) :
    (∃ fresh, fill v i b.slots = some (fresh,after.slots)) ∧
    after.heap = b.heap ∧ after.checked = b.checked ∧ after.reported = b.reported := by
  unfold commit at ran
  obtain ⟨⟨first,slots⟩,wrote,ran⟩ := AsyncElements.bindSome ran
  obtain ⟨_,_,ran⟩ := AsyncElements.bindSome ran
  obtain ⟨_,_,ran⟩ := AsyncElements.bindSome ran
  cases ran
  exact ⟨⟨first,wrote⟩,rfl,rfl,rfl⟩

theorem Batch.commit_writes {b after : Batch} {i k : Nat} {v : Datum}
    (ran : b.commit i k v = some after) (free : cell i b.slots = some none) :
    cell i after.slots = some (some v) ∧ vacant b.slots = vacant after.slots + 1 ∧
    after.slots.length = b.slots.length ∧
    (∀ u, fill u i after.slots = some (false,after.slots)) ∧
    (∀ j, j ≠ i → cell j after.slots = cell j b.slots) := by
  obtain ⟨slots,filled,there,count,len⟩ := fill_open free v
  obtain ⟨⟨first,wrote⟩,_,_,_⟩ := commit_frame ran
  rw [filled] at wrote
  have eq := (Prod.mk.inj (Option.some.inj wrote)).2
  rw [← eq]
  exact ⟨there,count,len,already_called there,fill_frame filled⟩

theorem Batch.compare_success {b after : Batch} {expected : List Datum}
    (ran : b.compare expected = some after) :
    after.checked = some true ↔ b.slots = expected.map some := by
  unfold compare at ran
  obtain ⟨_,ran⟩ := AsyncElements.guardSome ran
  obtain ⟨_,_,ran⟩ := AsyncElements.bindSome ran
  cases ran
  change some (matchesAll b.slots expected) = some true ↔ _
  rw [Option.some.injEq,matchesAll_iff]

theorem Batch.detached_failure {b : Batch} (openReport : b.reported = none)
    (unused : b.ledger.lookup 2 = some (.pending [])) :
    ∃ after, b.notify true false = some after ∧ after.reported = some false ∧
      after.ledger.lookup 2 = some (.settled (.rejected (.testError 1))) ∧
      after.ledger.unhandled = 2 :: b.ledger.unhandled := by
  let failed := Async.Outcome.rejected (.testError 1)
  let next := b.ledger.notify 2 [] failed
  have settle : b.ledger.settle 2 failed = some next :=
    Async.State.settle_pending unused failed rfl
  refine ⟨{b with ledger := next,reported := some false},?_,rfl,?_,rfl⟩
  · unfold notify
    rw [openReport]
    change (b.ledger.settle 2 failed >>= _) = _
    rw [settle]
    rfl
  · exact b.ledger.put_here _ _

end JsProof.Test262.AsyncClassAll
