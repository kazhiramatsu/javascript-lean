import Test262AsyncPromisePrototypeThen

/-!
Empty-input opening, exception timing, and retained method delivery. A fresh resolving pair is issued for the later thenable job.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromisePrototype
open AsyncPromiseOrder (Group State)
open PromiseMethod (Pair World Tag deferredJob)

inductive Product where
  | all | settled
  deriving Repr, DecidableEq, Lean.ToExpr

def Product.op : Product → AsyncPromiseIter.Op
  | .all => .all
  | .settled => .allSettled

inductive Hook where
  | get | call
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Pattern where
  | inherited (hook : Hook)
  | indexed (v : Values.Datum)
  deriving Repr, Lean.ToExpr

structure File where
  kind : Product
  change : Pattern
  yes : PromiseMethod.Handler
  no : PromiseMethod.Handler
  chained : Bool
  deriving Repr, Lean.ToExpr

def File.links (f : File) : List PromiseMethod.Link :=
  .thenPair f.yes f.no :: (if f.chained then [.thenPair .done .done] else [])

def Hook.install : Hook → Heap → Option Heap
  | .get => installGetter
  | .call => writeMethod

def Hook.expected : Hook → Async.Outcome
  | .get => .rejected (.object sentinel)
  | .call => .fulfilled (.object sentinel)

def Pattern.expected : Pattern → Async.Outcome
  | .inherited hook => hook.expected
  | .indexed _ => .fulfilled (.object result)

def base : State := {world := {nextObject := result}}
def saved : State := base.replace (base.world.bind "value" (.value (.object sentinel)))

structure Opened where
  heap : Heap
  group : Group
  picked : Pick
  world : World
  deriving Repr

-- The result capability exists before Get then. The result array is
-- produced synchronously by the empty-input clause. The finally block
-- deletes then after the resolver returns and before any reaction job.
def opening (op : Product) (hook : Hook) : Option Opened := do
  let edited ← hook.install initial
  let arg ← allocate edited source []
  let g := saved.makeGroup op.op 0
  let w := (saved.reserve g).world
  let a ← allocate arg result []
  let (p,t) ← select a
  let v ← AsyncPromiseOrder.complete g (project w p) (AsyncPromiseOrder.empty g)
  let h ← removeThen t
  let clean := dropView w v
  return ⟨h,g,p,clean.bind "promise" (.value (.promise g.cap.dest))⟩

theorem opening_iff {op : Product} {hook : Hook} {out : Opened} :
    opening op hook = some out ↔ ∃ edited arg a p t v h,
      hook.install initial = some edited ∧ allocate edited source [] = some arg ∧
      allocate arg result [] = some a ∧ select a = some (p,t) ∧
      (let g := saved.makeGroup op.op 0
       let w := (saved.reserve g).world
       AsyncPromiseOrder.complete g (project w p) (AsyncPromiseOrder.empty g) = some v ∧
       removeThen t = some h ∧
       out = ⟨h,g,p,(dropView w v).bind "promise" (.value (.promise g.cap.dest))⟩) := by
  let g := saved.makeGroup op.op 0
  let w := (saved.reserve g).world
  unfold opening
  constructor
  · intro ok
    obtain ⟨edited,installed,ok⟩ := Async.bind_some ok
    obtain ⟨arg,input,ok⟩ := Async.bind_some ok
    obtain ⟨a,output,ok⟩ := Async.bind_some ok
    obtain ⟨⟨p,t⟩,picked,ok⟩ := Async.bind_some ok
    obtain ⟨v,resolution,ok⟩ := Async.bind_some ok
    obtain ⟨h,deleted,ok⟩ := Async.bind_some ok
    cases ok
    exact ⟨edited,arg,a,p,t,v,h,installed,input,output,picked,resolution,deleted,rfl⟩
  · rintro ⟨edited,arg,a,p,t,v,h,installed,input,output,picked,resolution,deleted,rfl⟩
    rw [installed]
    change (allocate edited source [] >>= _) = _
    rw [input]
    change (allocate arg result [] >>= _) = _
    rw [output]
    change (select a >>= _) = _
    rw [picked]
    change (AsyncPromiseOrder.complete g (project w p) (AsyncPromiseOrder.empty g) >>= _) = _
    rw [resolution]
    change (removeThen t >>= _) = _
    rw [deleted]
    rfl

set_option maxRecDepth 8000
set_option exponentiation.threshold 4096

theorem retained (op : Product) :
    ∃ out, opening op .call = some out ∧ out.heap = plainHeap ∧
      out.picked = .callable ∧ out.world.getThen (.object result) = .none ∧
      out.world.tasks.lookup out.group.cap.dest = some (.pending []) ∧
      out.world.tasks.queue = [deferredJob out.group.cap.dest (.object result) captured] ∧
      out.world.claimed.contains out.group.cap.token = true := by
  cases op <;> exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem immediate_rejection (op : Product) :
    ∃ out, opening op .get = some out ∧ out.heap = changedLog ∧
      out.picked = .throwing ∧ out.world.getThen (.object result) = .none ∧
      out.world.tasks.lookup out.group.cap.dest = some (.settled (.rejected (.object sentinel))) ∧
      out.world.tasks.queue = [] ∧ out.world.claimed.contains out.group.cap.token = true := by
  cases op <;> exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem retained_called (op : Product) :
    ∃ out t, opening op .call = some out ∧
      PromiseMethod.engine.step out.world = some t ∧
      t.tasks.lookup out.group.cap.dest = some (.settled (.fulfilled (.object sentinel))) ∧
      t.tasks.queue = [] ∧
      t.trace = out.world.trace ++ [.dispatch out.group.cap.dest (.object result),
        .claim (out.world.pair out.group.cap.dest) (.fulfilled (.object sentinel)),
        .get (.object sentinel),.settle out.group.cap.dest (.fulfilled (.object sentinel))] := by
  cases op <;> exact ⟨_,_,rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.AsyncPromisePrototype
