import Test262AsyncGeneratorRequestsCompare

/-!
Promise ids follow allocation order. In the two eager programs the first next allocates promise 0 and its yield operand allocates promise 1, followed by the two pending next promises 2 and 3. The client references are looked up independently. Every then and catch allocates its own result promise.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorRequests
def Item.promise : Item → Nat
  | .first => 0
  | .second => 2
  | .third => 3

def watch (child : Nat) (client : Expect) : Ops :=
  [.alloc,.on client.request (.callback child client)]

def listen (child : Nat) (slot : Nat) (c : Watch) : Ops :=
  watch child ⟨slot,c.item.promise,c.expected,.simple⟩

def finish (slot source child : Nat) (method : Terminal) : Ops :=
  [.alloc,.on source (.finish slot child method)]

def collect (slot source child cap : Nat) : Ops :=
  [.alloc,.on source (.collect slot child cap)]

def aggregate (clients : Triple Watch) : Ops :=
  listen 4 0 clients.first ++ listen 5 1 clients.second ++ listen 6 2 clients.third ++
    [.alloc] ++ collect 0 4 8 7 ++ collect 1 5 9 7 ++ collect 2 6 10 7 ++
    finish 0 7 11 .success

def Selection.job (q : Selection) (slot : Nat) (counter : Option Values.Datum) : SelectionJob :=
  ⟨slot,q.item.promise,q.expected,counter⟩

def awaitValues (cap : Nat) : List SelectionJob → Ops
  | [] => [.settle cap Async.unitResult]
  | head :: rest => [.on head.request (.awaitValue cap head rest)]

def awaitClient (counter : Values.Datum) (clients : Triple Selection) : Ops :=
  [.alloc] ++ awaitValues 4 [clients.first.job 0 (some counter),clients.second.job 1 none,
    clients.third.job 2 none] ++ finish 0 4 5 .success

def eager (p : Producer) : Stream × Ops :=
  let a := (initial p).submit 0
  let b := a.1.submit 2
  let c := b.1.submit 3
  (c.1,a.2 ++ b.2 ++ c.2)

theorem eager_pending (p : Producer) :
    (eager p).1.buffer.pending = [0,2,3] ∧
    (eager p).1.buffer.delivered = [] ∧ (eager p).1.executing = true := by
  cases p <;> exact ⟨rfl,rfl,rfl⟩

theorem eager_ordered (p : Producer) : (eager p).1.Ordered :=
  (((initialized p).submit 0).submit 2).submit 3

theorem eager_waits : (eager .deferred).1.counter = 0 ∧
    (eager .deferred).1.resolver = some 1 ∧
    (eager .deferred).1.release.1.counter = 1 := ⟨rfl,rfl,rfl⟩

end JsProof.Test262.AsyncGeneratorRequests
