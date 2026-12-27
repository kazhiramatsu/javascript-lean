import Test262AsyncGeneratorRequestsListen

/-!
A call from the running generator enters the same queue. The nested listener is installed and valueisset is set before starting the first yield await. The outer handlers are installed only once that initial call has returned its promise. In both delayed programs release follows listener registration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorRequests
def beginJoined (producer : Producer) (callbacks : Triple Watch) : Batch :=
  let calls := eager producer
  let release := calls.1.release
  (⟨release.1,{waiting := [0,1,2]}⟩,calls.2 ++ aggregate callbacks ++ release.2)

def beginWaiting (before after : Values.Datum) (selections : Triple Selection) : Batch :=
  let stream := initial .deferred
  let test : Check := ⟨scalar stream.counter,.scalar before⟩
  let log : Log := {witnesses := [test]}
  if test.ok then
    let calls := eager .deferred
    let release := calls.1.release
    (⟨release.1,log⟩,calls.2 ++ awaitClient after selections ++ release.2)
  else (⟨stream,log⟩,[])

def operating (xs : Pair) : Stream :=
  { (initial (.literal xs)).enqueue 0 with executing := true }

def beginNested (xs : Pair) (callbacks : Triple Fields) : Batch :=
  let inner := (operating xs).submit 1
  let innerHandlers := watch 2 ⟨1,1,callbacks.second,.reentrant⟩ ++ finish 1 2 3 .catchOnly
  let active := {inner.1 with marked := true}
  let producing := active.pump 4
  let handlers := watch 5 ⟨0,0,callbacks.first,.early callbacks.third⟩ ++ finish 0 5 6 .catchOnly
  (⟨producing.1,{}⟩,.alloc :: (inner.2 ++ innerHandlers ++ producing.2 ++ handlers))

def Program.start : Program → Batch
  | .joined p callbacks => beginJoined p callbacks
  | .nested xs callbacks => beginNested xs callbacks
  | .waiting before after selections => beginWaiting before after selections

theorem inner_waits (xs : Pair) :
    (operating xs).submit 1 = ((operating xs).enqueue 1,[.alloc]) ∧
    ((operating xs).submit 1).1.marked = false ∧
    ((operating xs).submit 1).1.buffer.pending = [0,1] :=
  ⟨Stream.busy rfl _,rfl,rfl⟩

theorem nested_ready (xs : Pair) (callbacks : Triple Fields) :
    (beginNested xs callbacks).1.stream.marked = true ∧
    (beginNested xs callbacks).1.stream.buffer.pending = [0,1] ∧
    (beginNested xs callbacks).1.stream.buffer.delivered = [] := ⟨rfl,rfl,rfl⟩

theorem Program.ordered (p : Program) : p.start.1.stream.Ordered := by
  cases p with
  | joined producer callbacks => exact (eager_ordered producer).release
  | nested xs callbacks => rfl
  | waiting before after selections =>
    rw [Program.start,beginWaiting]
    dsimp only
    cases (Check.mk (scalar (initial .deferred).counter) (.scalar before)).ok <;> rfl

end JsProof.Test262.AsyncGeneratorRequests
