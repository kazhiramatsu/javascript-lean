import Test262ChainRejectionHeap

/-! The promise carrying a prototype property and the promise awaited for its value are distinct. The rejected original has no subscriber. The normal asyncTest result is a separate capability. -/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 21000
set_option maxHeartbeats 3800000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ChainRejection
open GeneratorMeta (V key num ascii str)
open Objects (Object ObjectId Heap)
open Values (Datum)
open AsyncEdge (Op Driver Transition)
open ChainAwait (Store)

inductive Tag where
  | a | d | x | y | e | done
  deriving DecidableEq

structure Data where
  heap : Store
  handles : List (ObjectId × Nat)
  actual : List Datum := []
  completions : List (List Async.Value) := []
  order : List Tag := []

abbrev State := AsyncEdge.World Tag Data
abbrev Task := Option (Data × List (AsyncEdge.Op Tag))

def fulfilled (x : Datum) := Async.Outcome.fulfilled (.scalar x)

def launch (p : Program) : Task := do
  let (id,h) ← basePromise initial "d"
  let (.normal (.primitive v),t) ← optional h .undef "b" | none
  -- Promise 0 is c.d. Promise 1 is the async result. The first await
  -- creates 2. asyncTest immediately subscribes and allocates 3.
  read t 2 "then" (.object 4)
  return ({ heap := t, handles := [(id,0)] },
    [.alloc,.settle 0 (fulfilled (datum p.init)),.alloc,
     .alloc,.settle 2 (fulfilled v),.on 2 .a,.alloc,.on 1 .done])

def member (d : Data) (fresh : Nat) (isReject : Bool) (field : String) (n : Nat)
    (selected : String) (tag : Tag) : Task := do
  let (id,v,h) ← putAndRead d.heap field n isReject selected
  let r := if isReject then Async.Outcome.rejected Async.undef else Async.unitResult
  return ({d with heap := h,handles := d.handles ++ [(id,fresh)]},
    [.alloc,.settle fresh r,.alloc,.settle (fresh+1) (fulfilled v),.on (fresh+1) tag])

theorem rejection_is_separate {d fresh field n selected tag u ops}
    (ok : member d fresh true field n selected tag = some (u,ops)) :
    ∃ id v h, putAndRead d.heap field n true selected = some (id,v,h) ∧
      u.handles = d.handles ++ [(id,fresh)] ∧
      ops = [.alloc,.settle fresh (.rejected Async.undef),.alloc,
        .settle (fresh+1) (fulfilled v),.on (fresh+1) tag] ∧ fresh ≠ fresh+1 := by
  obtain ⟨⟨id,v,h⟩,run,last⟩ := AsyncEdge.bind_some ok
  cases last
  exact ⟨_,_,_,run,rfl,rfl,Nat.ne_of_lt (Nat.lt_succ_self _)⟩

def advance (p : Program) (fresh : Nat) (d : Data) : Tag → Task
  | .a => do
    let [(id,0)] := d.handles | none
    let h ← subscribed d.heap "d" id
    return ({d with heap := h},[.on 0 .d])
  | .d => member d fresh false "x" p.x p.xRead .x
  | .x => member d fresh true "y" p.y p.yRead .y
  | .y => do
    let (id,u) ← basePromise d.heap "e"
    let t ← subscribed u "e" id
    return ({d with heap := t,handles := d.handles ++ [(id,fresh)]},
      [.alloc,.settle fresh (fulfilled (datum p.last)),.on fresh .e])
  | .e => some (d,[.settle 1 Async.unitResult])
  | .done => none

def expected (p : Program) : Tag → Datum
  | .a => p.a
  | .d => p.d
  | .x => p.xExpected
  | .y => p.yExpected
  | .e => p.e
  | .done => .undef

def reactBody (p : Program) (fresh : Nat) (s : Data) (job : Async.Job Tag) : Task := do
  let (tag,r) := job
  match tag,r with
  | .done,_ =>
    let args := match r with
      | .fulfilled _ => []
      | .rejected e => [e]
    return ({s with completions := s.completions ++ [args]},[.settle 3 Async.unitResult])
  | _,.fulfilled (.scalar v) =>
    let s := {s with actual := s.actual ++ [v]}
    if Harness.same v (expected p tag) then advance p fresh s tag
    else return (s,[.settle 1 (.rejected (.testError 0))])
  | _,.rejected e => return (s,[.settle 1 (.rejected e)])
  | _,_ => none

def react (p : Program) (fresh : Nat) (s : Data) (job : Async.Job Tag) : Task :=
  (reactBody p fresh s job).map fun (d,ops) => ({d with order := s.order ++ [job.1]},ops)

def passBody (p : Program) (d : Data) : Bool :=
  decide (d.actual = [p.a,p.d,p.xExpected,p.yExpected,p.e] ∧
    d.order = [.a,.d,.x,.y,.e,.done] ∧ d.completions = [[]] ∧
    d.handles.map Prod.snd = [0,4,6,8])

def driver (p : Program) : Driver Tag Data := ⟨launch p,react p,passBody p⟩

def rejected (s : State) : Bool :=
  match s.tasks.lookup 6 with
  | some (.settled (.rejected (.scalar .undef))) => true
  | _ => false

def check (p : Program) := ((driver p).run 6).any fun t =>
  passBody p t.data && rejected t && decide (t.tasks.unhandled = [6])

end JsProof.Test262.ChainRejection
