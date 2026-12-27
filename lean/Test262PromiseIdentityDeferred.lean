import Test262PromiseIdentitySelect

/-!
The mismatched constructor path alone allocates destination 1. A single deferred invocation calls the previously retrieved builtin with the original receiver. A TypeError during SpeciesConstructor rejects destination 1. An undefined constructor instead uses default species, allocating the child and registering the forwarding callbacks on pending source 0.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseIdentity
open PromiseLift (Val Heap Ledger Event target proto native ctorKey thenKey read log builtin initialArg otherArg)
open Objects (ObjectId)
open Values (Datum)

def launch (x : Owner) : Option Started := do
  let h ← replace (initial true) ctorKey x.value
  resolve h owner

def readState (x : Owner) :=
  log (setField true ctorKey x.value) (.read ctorKey source)

def schedule (x : Datum) : Started :=
  let (id,t) := allocate (readState (.replacement x))
  ⟨log t (.read thenKey source),.normal (.object id),some ⟨target,1,builtin⟩⟩

theorem native_start : launch .native = some ⟨readState .native,.normal source,none⟩ := rfl

theorem stored_start (x : Datum) : launch (.replacement x) = some (schedule x) := rfl

theorem scheduled (x : Datum) :
    let s := schedule x
    s.heap.extra.trace = [.read ctorKey source,.read thenKey source] ∧
    s.heap.extra.ledger.lookup 0 = some (.pending []) ∧
    s.heap.extra.ledger.lookup 1 = some (.pending []) ∧
    s.heap.extra.ledger.queue = [] ∧ s.heap.extra.ledger.unhandled = [] ∧
    s.next = some ⟨target,1,builtin⟩ ∧
    ∃ id, s.answer = .normal (.object id) ∧ id ≠ target ∧
      s.heap.node id = some {prototype := some proto} := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,_,rfl,(by intro bad; cases bad),rfl⟩

structure End where
  heap : Heap
  typeError : Option ObjectId := none
  deriving Repr

def invoke (h : Heap) (j : Job) : Heap :=
  log h (.invoke j.method (.object j.source) [.object initialArg,.object otherArg])

def reject (h : Heap) (dest : Nat) : Option End := do
  let (err,t) := h.allocate {}
  let m ← t.extra.ledger.settle dest (.rejected (.object err))
  return ⟨update t m,some err⟩

def link : PromiseLift.Registration := ⟨2,.object initialArg,.object otherArg⟩

def forward (h : Heap) : Option End := do
  let (_,t) := allocate h
  guard (h.extra.ledger.fresh == link.result)
  let m ← t.extra.ledger.subscribe 0 link
  return ⟨update t m,none⟩

def deliver (h : Heap) (j : Job) : Option End := do
  guard (j.source == target && j.destination == 1 && j.method == builtin)
  let some (.pending []) := h.extra.ledger.lookup 0 | none
  let some (.pending []) := h.extra.ledger.lookup j.destination | none
  let (result,t) ← PromiseLift.species (invoke h j) j.source (.object j.source)
  match result with
  | .typeError => reject t j.destination
  | .normal (.object id) =>
    guard (id == native)
    forward t
  | _ => none

def drain (s : Started) : Option End :=
  match s.next with
  | none => some ⟨s.heap,none⟩
  | some j => deliver s.heap j

def checkpoint (x : Datum) : Heap :=
  let s := schedule x
  let t := invoke s.heap ⟨target,1,builtin⟩
  log t (.read ctorKey source)

def rejected (x : Datum) : End :=
  let (err,t) := (checkpoint x).allocate {}
  ⟨update t (t.extra.ledger.notify 1 [] (.rejected (.object err))),some err⟩

def forwarded : End :=
  let (_,t) := allocate (checkpoint .undef)
  ⟨update t (t.extra.ledger.put 0 (.pending [link])),none⟩

theorem fallback : drain (schedule .undef) = some forwarded := rfl

theorem invalid (x : Datum) (bad : x ≠ .undef) : drain (schedule x) = some (rejected x) := by
  cases x <;> first | rfl | exact False.elim (bad rfl)

end JsProof.Test262.PromiseIdentity
