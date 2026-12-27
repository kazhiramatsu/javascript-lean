import Test262PrivateGeneratorParse
import Test262PrivateGeneratorPrepare
import Test262PrivateGeneratorDelegate

/-!
Property lookup precedes argument evaluation. A successful call exposes
the getter, its actual private method identity, the literal array, the
fresh suspended generator and the first observed delegate result.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.PrivateGenerator
open Values Objects

def Request.invoke (req : Request) (w : World) : Option (Generators.Result × World) := do
  let receiver ← bound w.heap req.receiver
  let fn ← select w receiver req.name
  let capture ← lookup fn w.table.methods
  let (_,args) ← materialize w.heap req.items
  let (it,ready) := start args capture.owner receiver req.items
  let (.normal result,after) ← Generators.next (applyCode 1) ready it | none
  return (result,{w with heap := after})

def Request.Launched (req : Request) (w : World) (arr it : ObjectId) (ready : Store) : Prop :=
  ∃ receiver fn capture args,
    bound w.heap req.receiver = some receiver ∧ Selected w receiver req.name fn ∧
    lookup fn w.table.methods = some capture ∧
    materialize w.heap req.items = some (arr,args) ∧
    w.heap.node arr = none ∧ args.node it = none ∧ arr ≠ it ∧
    start args capture.owner receiver req.items = (it,ready) ∧ Dense ready arr req.items ∧
    Generators.status ready it = some (.suspendedStart (activation capture.owner receiver req.items))

def Request.Executed (req : Request) (w : World) (result : Generators.Result)
    (after : World) : Prop :=
  ∃ arr it ready, req.Launched w arr it ready ∧
    Generators.next (applyCode 1) ready it = some (.normal result,after.heap) ∧
    result = current req.items ∧ FrameKept ready after.heap ∧ after.table = w.table

theorem Request.executed {req : Request} {w result after}
    (ok : req.invoke w = some (result,after)) :
    req.Executed w result after := by
  rw [invoke] at ok
  obtain ⟨receiver,source,ok⟩ := Fields.splitBind ok
  obtain ⟨fn,hit,ok⟩ := Fields.splitBind ok
  obtain ⟨capture,registered,ok⟩ := Fields.splitBind ok
  obtain ⟨⟨arr,args⟩,literalOK,ok⟩ := Fields.splitBind ok
  let it := (start args capture.owner receiver req.items).1
  let ready := (start args capture.owner receiver req.items).2
  change (do
    let (.normal value,final) ← Generators.next (applyCode 1) ready it | none
    return (value,{w with heap := final})) = some (result,after) at ok
  obtain ⟨fresh,_,dense,_⟩ := materialized literalOK
  obtain ⟨unallocated,status,pending,keeps,_⟩ := started args capture.owner receiver req.items
  obtain ⟨final,done,_,frame,_⟩ := one_next pending
  have apart : arr ≠ it := by
    intro eq
    obtain ⟨_,node,_⟩ := dense
    change args.node it = none at unallocated
    rw [eq] at node
    rw [unallocated] at node
    cases node
  change Generators.next (applyCode 1) ready it =
    some (.normal (current req.items),final) at done
  rw [done] at ok
  cases ok
  exact ⟨arr,it,ready,
    ⟨receiver,fn,capture,args,source,selected hit,registered,literalOK,fresh,unallocated,apart,
      rfl,dense.frame keeps,status⟩,done,rfl,frame,rfl⟩

theorem Request.Launched.all_steps {req : Request} {w arr it ready}
    (launch : req.Launched w arr it ready) (n : Nat) :
    ∃ final, repeatNext ready it n = some (PrivateGenerator.expected req.items n,final) ∧
      FrameKept ready final ∧ Dense final arr req.items := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,dense,initial⟩ := launch
  obtain ⟨final,trace,same⟩ := all_next (.inl (.inl initial)) n
  exact ⟨final,trace,same,same.dense dense⟩

theorem Request.Executed.first_cell {req : Request} {w result after x xs}
    (ran : req.Executed w result after) (nonempty : req.items = x :: xs) :
    result = ⟨x,false⟩ ∧
      ∃ arr, w.heap.node arr = none ∧
        ∀ call, Get call after.heap arr (Assign.indexKey 0) (.object arr) 1
          (.normal (.primitive x),after.heap) := by
  obtain ⟨arr,_,_,launch,_,actual,frame,_⟩ := ran
  obtain ⟨_,_,_,_,_,_,_,_,fresh,_,_,_,dense,_⟩ := launch
  rw [nonempty] at actual dense
  exact ⟨actual,arr,fresh,fun call => (frame.dense dense).read (i := 0) rfl call 0⟩

theorem Request.Executed.empty {req : Request} {w result after}
    (ran : req.Executed w result after) (empty : req.items = []) :
    result = ⟨.undef,true⟩ := by
  obtain ⟨_,_,_,_,_,actual,_⟩ := ran
  rw [empty] at actual
  exact actual
end JsProof.Test262.Classes.PrivateGenerator
