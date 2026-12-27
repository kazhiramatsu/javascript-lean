import Test262AsyncGeneratorRequestsLaunch

/-!
Explicit consequences for the actual two-yield shapes. These local equalities take completed yield values as inputs. The shared promise driver supplies those values during a Script run. In particular, processing of request two starts before the first callback can submit request three.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorRequests
def shown (v : Values.Datum) : Response := .item (.scalar v) false

def tick (n : Nat) : Values.Datum := .number (Values.Number.ofNat n)

def afterFirst (s : Stream) (fresh : Nat) (v : Values.Datum) : Stream :=
  (s.complete fresh 0 s.buffer.pending.tail v).1

theorem reentrant_active (xs : Pair) (callbacks : Triple Fields) (fresh id : Nat) :
    let before := (beginNested xs callbacks).1.stream
    let active := afterFirst before fresh xs.first
    active.buffer.delivered = [(0,shown xs.first)] ∧ active.marked = true ∧
    active.executing = true ∧ active.buffer.pending = [1] ∧
    active.submit id = (active.enqueue id,[.alloc]) ∧
    (active.submit id).1.buffer.pending = [1,id] :=
  ⟨rfl,rfl,rfl,rfl,Stream.busy rfl _,rfl⟩

theorem reentrant_done (xs : Pair) (callbacks : Triple Fields) (fresh id next : Nat) :
    let before := (beginNested xs callbacks).1.stream
    let active := afterFirst before fresh xs.first
    let result := (active.submit id).1.complete next 1 [id] xs.second
    result.1.buffer.delivered = [(0,shown xs.first),(1,shown xs.second),(id,ended)] ∧
    result.1.buffer.pending = [] ∧ result.1.executing = false ∧
    result.2 = [settle 1 (shown xs.second),settle id ended] := ⟨rfl,rfl,rfl,rfl⟩

theorem deferred_first (fresh : Nat) :
    let first := (eager .deferred).1.release.1
    let result := first.complete fresh 0 [2,3] (tick 1)
    first.counter = 1 ∧ result.1.counter = 2 ∧ result.1.executing = true ∧
    result.1.buffer.pending = [2,3] ∧
    result.2 = settle 0 (shown (tick 1)) :: pauseScalar fresh 2 1 (scalar 2) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem eager_done (producer : Producer) (v w : Values.Datum) (fresh next : Nat) :
    let first := (eager producer).1.release.1
    let second := afterFirst first fresh v
    let result := second.complete next 2 [3] w
    result.1.buffer.delivered = [(0,shown v),(2,shown w),(3,ended)] ∧
    result.1.buffer.pending = [] ∧ result.1.executing = false ∧
    result.2 = [settle 2 (shown w),settle 3 ended] := by
  cases producer <;> exact ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.AsyncGeneratorRequests
