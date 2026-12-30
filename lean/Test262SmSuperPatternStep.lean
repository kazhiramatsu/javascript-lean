import Test262SmSuperPatternSetter
import Test262SmSuperIterationValues

/-!
Each individual target is resolved in the heap preceding that iterator step. Frame preservation keeps the prepared class, source array, and receiver valid across allocations and appends.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperPattern
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open SmSuperSpread (cls)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)

open SmSuperAccess (constant)


open SmSuperDelete (Finds Finished receiver enter Seen stack)

open SmSuperAccess (hooks)
open AsyncActivation (bindThis)

open SmSuperAbsent (Caught caught issue after methodObject)

open SmSuperDispatch (number)
open Objects.Iteration

open SmSuperDelete (install installed Installed)


open SmSuperIteration.Items (cursor emitted measure)
def result (x : V) := IteratorResult.object 0 x false
def added (h : Store) (x : V) := (h.allocate (result x)).2

-- Start in h. Compute the target reference in h, step the array
-- iterator, inspect done and value, then use the saved reference.
structure Item (p : Program) (slot i f : Nat) (field : String) (x : V)
    (o : Object) (h t : Store) : Prop where
  target : SuperRef.resolve 15 (constant (.object 21)) (constant (str field)) h =
    some (.normal (pending field),h)
  pull : Indexed.Step (Indexed.plain SmSuperSpread.layout) (cursor h i) (emitted h i x)
  created : IteratorResult.Created h 0 x false h.nodes.length (added h x)
  more : Get deny (added h x) h.nodes.length IteratorResult.doneKey (.object h.nodes.length)
    1 (.normal (flag false),added h x)
  value : Get deny (added h x) h.nodes.length IteratorResult.valueKey (.object h.nodes.length)
    1 (.normal x,added h x)
  write : Setter p slot i f field x o (added h x) t

structure Stable (p : Program) (h : Store) : Prop where
  root : h.node 0 = some FunctionNew.root
  array : h.node 4 = some SmArrayTarget.arrayPrototype
  iterator : h.node 6 = some SmSuperSpread.iteratorProto
  base : h.node 10 = some proto2
  source : h.node 14 = some (SmSuperPattern.source p)
  child : h.node 15 = some h4
  recv : h.node 21 = some (receiver 15)

theorem Stable.add {p h} (r : Stable p h) (o : Object) : Stable p (h.allocate o).2 :=
  ⟨Heap.allocate_preserves r.root o,Heap.allocate_preserves r.array o,
    Heap.allocate_preserves r.iterator o,Heap.allocate_preserves r.base o,
    Heap.allocate_preserves r.source o,Heap.allocate_preserves r.child o,Heap.allocate_preserves r.recv o⟩

theorem Stable.outside {p h} (r : Stable p h) {slot : Nat} (fresh : 21 < slot) (o : Object) :
    Stable p (h.setNode slot o) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact (Heap.node_setNode_other h (Nat.ne_of_lt (Nat.lt_of_le_of_lt (by decide : 0 ≤ 21) fresh)) o).trans r.root
  · exact (Heap.node_setNode_other h (Nat.ne_of_lt (Nat.lt_of_le_of_lt (by decide : 4 ≤ 21) fresh)) o).trans r.array
  · exact (Heap.node_setNode_other h (Nat.ne_of_lt (Nat.lt_of_le_of_lt (by decide : 6 ≤ 21) fresh)) o).trans r.iterator
  · exact (Heap.node_setNode_other h (Nat.ne_of_lt (Nat.lt_of_le_of_lt (by decide : 10 ≤ 21) fresh)) o).trans r.base
  · exact (Heap.node_setNode_other h (Nat.ne_of_lt (Nat.lt_of_le_of_lt (by decide : 14 ≤ 21) fresh)) o).trans r.source
  · exact (Heap.node_setNode_other h (Nat.ne_of_lt (Nat.lt_of_le_of_lt (by decide : 15 ≤ 21) fresh)) o).trans r.child
  · exact (Heap.node_setNode_other h (Nat.ne_of_lt fresh) o).trans r.recv

theorem readData {h : Store} {j k v o} (node : h.node j = some o)
    {w e c} (field : o.own k = some (.data v w e c)) : Indexed.read h j k = some v := by
  have enough : 1 ≤ h.nodes.length := Nat.lt_of_le_of_lt (Nat.zero_le _) (Heap.node_lt node)
  exact repack (search_iff.mp (Search.mono (.own (n:=0) node field) enough)) rfl

variable {p : Program} {h : Store} {slot i f : Nat} {field : String} {x : V} {o : Object}

theorem Stable.pull (r : Stable p h) (lt : i < 2)
    (hit : (SmSuperPattern.source p).own (Assign.indexKey i) = some (.fresh x)) :
    Indexed.Step (Indexed.plain SmSuperSpread.layout) (cursor h i) (emitted h i x) := by
  have len : Indexed.read h 14 Assign.lengthKey = some (num 2) :=
    readData (w:=true) (e:=false) (c:=false) r.source rfl
  have read := readData (v:=x) (w:=true) (e:=true) (c:=true) r.source hit
  apply Indexed.Step.emit (a:=14) rfl (measure len i) (by decide) lt
  exact Indexed.Selected.value (congrArg (Option.map (fun v => (v,cursor h (i+1)))) read)

theorem Stable.target (r : Stable p h) (field : String) :
    SuperRef.resolve 15 (constant (.object 21)) (constant (str field)) h =
      some (.normal (pending field),h) :=
  SuperRef.resolved.mpr ⟨h,h4,rfl,rfl,r.child,rfl⟩

theorem process (r : Stable p h) (lt : i < 2)
    (read : (SmSuperPattern.source p).own (Assign.indexKey i) = some (.fresh x))
    (hit : proto2.own (key field) = some (.accessor none (some f) false false))
    (value : expected p f = some x) {t : Store} (push : Pushed (added h x) slot i x o t) :
    Item p slot i f field x o h t := by
  have allocation := IteratorResult.created h 0 x false
  exact ⟨r.target _,r.pull lt read,allocation,(allocation.reads deny).2,(allocation.reads deny).1,
    setter (Heap.allocate_preserves r.base _) hit value push⟩

end JsProof.Test262.SmSuperPattern
