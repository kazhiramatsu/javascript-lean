import Test262DateCopySlot

/-!
Two distinct function objects shadow inherited writable methods.
Assignments modify the newly allocated receiver and preserve the
Date slot, which is separate from the ordinary property list.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateCopy
open Objects Objects.Dates
open GeneratorMeta (key)
open DatePrecision (Ready realm)

def fn : Object := {prototype := some realm.functionProto}

def update (w : World S) (j : ObjectId) (o : Object) : World S :=
  {w with heap := w.heap.setNode j o}

variable {w t : World S} {i f k : ObjectId} {e : Epoch}

theorem preserve (pre : w.extendsHeap t) (fresh : w.heap.node i = none) (o : Object) :
    w.extendsHeap (update t i o) := by
  refine ⟨pre.1,?_⟩
  intro j a hit
  have diff : j ≠ i := by intro eq; cases eq; rw [hit] at fresh; cases fresh
  obtain ⟨after,slot⟩ := pre.2 j a hit
  exact ⟨(Heap.node_setNode_other _ diff _).trans after,slot⟩

def first (f : ObjectId) := (DateRealm.plain realm).put (key "toString") (.fresh (.object f))
def both (f k : ObjectId) := (first f).put (key "valueOf") (.fresh (.object k))

def SetMethod (w : World S) (i : ObjectId) (name : String) (f : ObjectId) (t : World S) :=
  ∀ ops, Set ops w.heap i (key name) (.object f) (.object i) 2 (.normal true,t.heap)

structure Patched (t : World S) (i f k : ObjectId) (e : Epoch) : Prop where
  node : t.heap.node i = some (both f k)
  firstFn : t.heap.node f = some fn
  secondFn : t.heap.node k = some fn
  distinct : f ≠ k
  preserved : t.internal i = some e

theorem Patched.keep (obj : Patched w i f k e) (ext : w.extendsHeap t) :
    Patched t i f k e :=
  ⟨(ext.2 _ _ obj.node).1,(ext.2 _ _ obj.firstFn).1,(ext.2 _ _ obj.secondFn).1,
    obj.distinct,(ext.2 _ _ obj.node).2.trans obj.preserved⟩

def Installed (w : World S) (i f k : ObjectId) (e : Epoch) (t : World S) :=
  ∃ a, DateRealm.Created realm w e i a ∧
    let b := a.push fn none
    let c := update b i (first f)
    let d := c.push fn none
    f = a.heap.nodes.length ∧ k = c.heap.nodes.length ∧
    SetMethod b i "toString" f c ∧ SetMethod d i "valueOf" k t ∧
    t = update d i (both f k)

theorem install (pre : Ready w) (valid : e.Valid) :
    ∃ i f k t, Installed w i f k e t ∧ Patched t i f k e ∧ w.extendsHeap t := by
  obtain ⟨i,a,made⟩ := DateRealm.create pre.active valid
  let f := a.heap.nodes.length
  let b := a.push fn none
  let c := update b i (first f)
  let k := c.heap.nodes.length
  let d := c.push fn none
  let t := update d i (both f k)
  obtain ⟨_,fnode,_,ab⟩ := World.pushed a fn none
  obtain ⟨ib,old⟩ := ab.2 i _ made.holds.node
  have wb := World.append made.extendsOld ab
  have wc : w.extendsHeap c := preserve wb made.fresh _
  have ic : c.heap.node i = some (first f) := Heap.node_setNode ib _
  have fi : f ≠ i := Nat.ne_of_gt (Heap.node_lt made.holds.node)
  have fc : c.heap.node f = some fn := (Heap.node_setNode_other _ fi _).trans fnode
  obtain ⟨_,knode,_,cd⟩ := World.pushed c fn none
  obtain ⟨idate,old2⟩ := cd.2 i _ ic
  have wd := World.append wc cd
  have ki : k ≠ i := Nat.ne_of_gt (Heap.node_lt ic)
  have slot : c.internal i = some e := old.trans made.holds.slot
  refine ⟨i,f,k,t,⟨a,made,rfl,rfl,?_,?_,rfl⟩,?_,preserve wd made.fresh _⟩
  · exact fun _ => ⟨_,.parent ib rfl rfl (.own (pre.keep wb).methods rfl),.data (.create ib rfl rfl)⟩
  · exact fun _ => ⟨_,.parent idate rfl rfl (.own (pre.keep wd).methods rfl),
      .data (.create idate rfl rfl)⟩
  · exact ⟨Heap.node_setNode idate _,(Heap.node_setNode_other _ fi _).trans (cd.2 _ _ fc).1,
      (Heap.node_setNode_other _ ki _).trans knode,Nat.ne_of_lt (Heap.node_lt fc),old2.trans slot⟩

end JsProof.Test262.DateCopy
