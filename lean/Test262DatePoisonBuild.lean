import Test262DateFailureStop

/-!
Arguments to new Date are evaluated before Date performs any coercion.
Model each private constructor, the value field, and its two distinct
function allocations. All three assignments use the ordinary Set rule.
The inherited conversion methods are writable data properties.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DatePoison
open Objects Objects.Dates
open GeneratorMeta (V key)
open IntrinsicOwn (HasSlot Reads)
open DateFailure (Available)

abbrev State := World Nat
def harness : DateFailure.Harness := ⟨5,6⟩

def data (i : ObjectId) := Descriptor.data (.object i) true false true
def root : Object := {properties := [(Conversion.valueOfKey,data 7),(Conversion.toStringKey,data 8)]}
def base : Object := {prototype := some 0,properties := [(key "constructor",data 2)]}
def function : Object := {prototype := some 3}
def owner (i : ObjectId) (w : Bool) :=
  function.put (key "prototype") (.data (.object i) w false false)
def blank : Object := {prototype := some 1}
def initial : State :=
  let err := ({prototype := some 0} : Object).put (key "constructor") (data 5)
  ⟨⟨[root,base,owner 1 true,{prototype := some 0},owner 9 false,owner 6 true,
    err,function,function,{prototype := some 0}],0⟩,fun _ => none⟩

structure Ready (w : State) : Prop where
  object : w.heap.node 0 = some root
  parent : w.heap.node 1 = some base
  constructor : HasSlot w.heap 2 (key "prototype") (.data (.object 1) true false false)
  date : HasSlot w.heap 4 (key "prototype") (.data (.object 9) false false false)
  error : Available harness w

theorem ready : Ready initial :=
  ⟨rfl,rfl,⟨owner 1 true,rfl,rfl⟩,⟨owner 9 false,rfl,rfl⟩,
   ⟨⟨owner 6 true,rfl,rfl⟩,⟨({prototype := some 0} : Object).put
    (key "constructor") (data 5),rfl,rfl⟩⟩⟩

variable {w t u : State} {j f k : ObjectId}

theorem Ready.keep (pre : Ready w) (ext : w.extendsHeap t) : Ready t :=
  ⟨(ext.2 _ _ pre.object).1,(ext.2 _ _ pre.parent).1,
   DateRealm.keeps ext pre.constructor,DateRealm.keeps ext pre.date,pre.error.keep ext⟩

def write (w : State) (j : ObjectId) (o : Object) : State := {w with heap := w.heap.setNode j o}

theorem survives (pre : w.extendsHeap t) (fresh : w.heap.node j = none) (o : Object) :
    w.extendsHeap (write t j o) := by
  refine ⟨pre.1,?_⟩
  intro i a hit
  have diff : i ≠ j := by intro eq;cases eq;rw [hit] at fresh;cases fresh
  obtain ⟨after,slot⟩ := pre.2 i a hit
  exact ⟨(Heap.node_setNode_other _ diff _).trans after,slot⟩

def literal (n : Nat) : V := .primitive (.number (.ofNat n))
def first (n : Nat) := blank.put (key "value") (.fresh (literal n))
def second (n : Nat) (f : ObjectId) :=
  (first n).put Conversion.valueOfKey (.fresh (.object f))
def complete (n : Nat) (f k : ObjectId) :=
  (second n f).put Conversion.toStringKey (.fresh (.object k))

def Wrote (w : State) (j : ObjectId) (key : Key) (v : V) (t : State) :=
  ∀ call, Set call w.heap j key v (.object j) 3 (.normal true,t.heap)

structure Instance (n : Nat) (w : State) (j f k : ObjectId) : Prop where
  node : w.heap.node j = some (complete n f k)
  method : w.heap.node f = some function
  fallback : w.heap.node k = some function
  distinct : f ≠ k
  unbranded : w.internal j = none

theorem Instance.keep {n} (h : Instance n w j f k) (ext : w.extendsHeap t) :
    Instance n t j f k :=
  ⟨(ext.2 _ _ h.node).1,(ext.2 _ _ h.method).1,(ext.2 _ _ h.fallback).1,h.distinct,
    (ext.2 _ _ h.node).2.trans h.unbranded⟩

def Built (w : State) (n : Nat) (j f k : ObjectId) (t : State) :=
  let a := w.push blank none
  let b := write a j (first n)
  let c := b.push function none
  let d := write c j (second n f)
  let e := d.push function none
  Reads w.heap 2 (key "prototype") (.object 1) ∧
    j = w.heap.nodes.length ∧ f = b.heap.nodes.length ∧ k = d.heap.nodes.length ∧
    Wrote a j (key "value") (literal n) b ∧
    Wrote c j Conversion.valueOfKey (.object f) d ∧
    Wrote e j Conversion.toStringKey (.object k) t ∧
    t = write e j (complete n f k) ∧ Instance n t j f k ∧ w.extendsHeap t

theorem build (pre : Ready w) (n : Nat) : ∃ j f k t, Built w n j f k t := by
  let j := w.heap.nodes.length
  let a := w.push blank none
  let b := write a j (first n)
  let f := b.heap.nodes.length
  let c := b.push function none
  let d := write c j (second n f)
  let k := d.heap.nodes.length
  let e := d.push function none
  let t := write e j (complete n f k)
  obtain ⟨fresh,node,slot,ea⟩ := World.pushed w blank none
  have readyA := pre.keep ea
  have jb : b.heap.node j = some (first n) := Heap.node_setNode node _
  have eb : w.extendsHeap b := survives ea fresh _
  obtain ⟨_,fnode,_,bc⟩ := World.pushed b function none
  obtain ⟨jc,old⟩ := bc.2 j _ jb
  have readyC := pre.keep (World.append eb bc)
  have jd : d.heap.node j = some (second n f) := Heap.node_setNode jc _
  have ed : w.extendsHeap d := survives (World.append eb bc) fresh _
  have fj : f ≠ j := Nat.ne_of_gt (Heap.node_lt jb)
  have fd : d.heap.node f = some function := (Heap.node_setNode_other _ fj _).trans fnode
  obtain ⟨_,knode,_,de⟩ := World.pushed d function none
  obtain ⟨je,old2⟩ := de.2 j _ jd
  have readyE := pre.keep (World.append ed de)
  have kj : k ≠ j := Nat.ne_of_gt (Heap.node_lt jd)
  refine ⟨j,f,k,t,pre.constructor.read,rfl,rfl,rfl,?_,?_,?_,rfl,?_,
    survives (World.append ed de) fresh _⟩
  · intro _
    exact ⟨none,.parent node rfl rfl (.parent readyA.parent rfl rfl
      (.missing readyA.object rfl rfl)),.absent (.create node rfl rfl)⟩
  · intro _
    exact ⟨_,.parent jc rfl rfl (.parent readyC.parent rfl rfl
      (.own readyC.object rfl)),.data (.create jc rfl rfl)⟩
  · intro _
    exact ⟨_,.parent je rfl rfl (.parent readyE.parent rfl rfl
      (.own readyE.object rfl)),.data (.create je rfl rfl)⟩
  · exact ⟨Heap.node_setNode je _,
      (Heap.node_setNode_other _ fj _).trans (de.2 _ _ fd).1,
      (Heap.node_setNode_other _ kj _).trans knode,Nat.ne_of_lt (Heap.node_lt fd),
      old2.trans (old.trans slot)⟩

end JsProof.Test262.DatePoison
