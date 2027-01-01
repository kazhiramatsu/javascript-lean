import FlowInput

namespace UserProof
open JsProof.Flow
open JsProof.Objects (Search Descriptor Object)
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000

abbrev m := FlowInput.program
def storage := key "n"
def field := key "x"
def data (n : Int) := Descriptor.fresh (big n)
def access := Descriptor.accessor (some 1) (some 2) true true
def Slot (h : Heap) (i : Nat) (o : Object) (n : Int) := Own m h i o storage (data n)
def Path (h : Heap) (i j : Nat) :=
  Proxy.barrier h i field = none ∧ Search h i field h.nodes.length (some ⟨j,access⟩)
def put (h : Heap) (i : Nat) (o : Object) (n : Int) := updateOwn h i o storage (data n)

def getter : Contract where
  name := "read"
  pre := fun h r args => args = [] ∧ ∃ i o n, r = .object i ∧ Slot h i o n
  post := fun h r _ out t => ∀ i o n, r = .object i → Slot h i o n →
    out = .ok (big n) ∧ t = put h i o (n+1)

def setter : Contract where
  name := "write"
  pre := fun h r args => ∃ i o n v, r = .object i ∧ Slot h i o n ∧ args = [big v]
  post := fun h r args out t => ∀ i o n v, r = .object i → Slot h i o n → args = [big v] →
    out = .ok (big (n+v)) ∧ t = put h i o (n+v)

def bump : Contract where
  name := "bump"
  pre := fun h _ args => ∃ i j o n, args = [.object i] ∧ Slot h i o n ∧ Path h i j
  post := fun h _ args out t => ∃ i j o n, args = [.object i] ∧ Slot h i o n ∧ Path h i j ∧
    out = .ok (big n) ∧ Path t i j ∧
    (∀ p, p ≠ i → t.node p = h.node p) ∧
    ∃ changed, Slot t i changed ((n+1)+(n+1)) ∧
      changed.prototype = o.prototype ∧ changed.extensible = o.extensible ∧
      (∀ q, q ≠ storage → changed.own q = o.own q)

def contracts := [getter,setter,bump]
def first : Decl := ⟨"read",[],true,[.ret (.update true true (.get .self storage))]⟩
def second : Decl := ⟨"write",["v"],true,[
  .ret (.modify .add (.get .self storage) (.ident "v"))]⟩
def third : Decl := ⟨"bump",["box"],true,[.ret (.update true true (.get (.ident "box") field))]⟩

theorem live : ∃ h i o, Extension m h ∧ validValue h (.object i) ∧ Slot h i o 0 ∧ Path h i i := by
  let o : Object := {prototype := some 0, properties := [(field,access),(storage,data 0)]}
  have ok : RecordOK m (Module.initial m).heap o := by
    refine ⟨Module.root_valid m,?_,?_,?_⟩
    · intro i eq; cases eq; rfl
    · exact .cons (by intro q mem; cases List.mem_singleton.mp mem; decide)
        (.cons (by intro _ mem; cases mem) .nil)
    · intro k d mem
      cases mem with
      | head =>
        refine ⟨(JsProof.Values.Datum.wellFormed_iff (.text [120])).mp rfl,?_⟩
        constructor <;> intro j eq <;> cases eq <;> rfl
      | tail _ rest =>
        cases List.mem_singleton.mp rest
        exact ⟨(JsProof.Values.Datum.wellFormed_iff (.text [110])).mp rfl,trivial⟩
  let ext := Extension.initial m
  have node := JsProof.Objects.Heap.node_allocate (Module.initial m).heap o
  have ord := ext.freshObject o
  refine ⟨_,_,o,ext.allocate ok,⟨o,node⟩,⟨ord,node,rfl,rfl,rfl⟩,rfl,?_⟩
  exact Own.lookup (m := m) (o := o) ⟨ord,node,rfl,rfl,rfl⟩

theorem same {h i o o' a b} (slot : Slot h i o a) (other : Slot h i o' b) :
    o = o' ∧ a = b := by
  have eq := Option.some.inj (slot.node.symm.trans other.node)
  subst o'
  have value := Option.some.inj (slot.field.symm.trans other.field)
  cases value
  exact ⟨rfl,rfl⟩

theorem read_ok : Satisfies m contracts first getter := by
  refine ⟨rfl,?_,?_⟩
  · obtain ⟨h,i,o,ext,val,hit,_⟩ := live
    exact ⟨h,.object i,[],⟨.inr ext,val,fun _ mem => by cases mem⟩,rfl,i,o,0,rfl,hit⟩
  · rintro h _ _ ⟨rfl,i,o,n,rfl,hit⟩
    let s : World := ⟨h,[[]],.object i⟩
    let t := {s with heap := put h i o (n+1)}
    have recv : Runs (guarded m contracts) (eval m .self) s (.ok (.object i)) s := .read .done
    have read : Runs (guarded m contracts) (Act.readAt m i storage) s (.ok (big n)) s :=
      Own.read (s := s) hit
    have write : Runs (guarded m contracts) (Act.writeAt m i storage (big (n+1))) s (.ok (big (n+1))) t :=
      Own.write (s := s) hit _
    refine ⟨.ok (big n),t,Runs.returned ?_,?_⟩
    · exact Runs.updateBig (recv.memberRef storage) .done read.readReference write.writeReference
    · intro j a b eq other
      cases eq
      obtain ⟨rfl,rfl⟩ := same hit other
      exact ⟨rfl,rfl⟩

theorem write_ok : Satisfies m contracts second setter := by
  refine ⟨rfl,?_,?_⟩
  · obtain ⟨h,i,o,ext,val,hit,_⟩ := live
    refine ⟨h,.object i,[big 1],⟨.inr ext,val,?_⟩,i,o,0,1,rfl,hit,rfl⟩
    intro v mem
    cases List.mem_singleton.mp mem; trivial
  · rintro h _ _ ⟨i,o,n,v,rfl,hit,rfl⟩
    let s : World := ⟨h,[Env.params ["v"] [big v]],.object i⟩
    let t := {s with heap := put h i o (n+v)}
    have recv : Runs (guarded m contracts) (eval m .self) s (.ok (.object i)) s := .read .done
    have read : Runs (guarded m contracts) (Act.readAt m i storage) s (.ok (big n)) s :=
      Own.read (s := s) hit
    have write : Runs (guarded m contracts) (Act.writeAt m i storage (big (n+v))) s (.ok (big (n+v))) t :=
      Own.write (s := s) hit _
    refine ⟨.ok (big (n+v)),t,Runs.returned ?_,?_⟩
    · exact Runs.modify (y := big v) (w := s) (recv.memberRef storage) .done read.readReference
        rfl (.localValue rfl) rfl write.writeReference
    · intro j a b d eq other args
      cases eq
      cases args
      obtain ⟨rfl,rfl⟩ := same hit other
      exact ⟨rfl,rfl⟩

/-- The getter mutates the receiver before the setter is even looked up.
The setter sees n+1 as both its argument and its incoming storage. -/
theorem bump_ok : Satisfies m contracts third bump := by
  refine ⟨rfl,?_,?_⟩
  · obtain ⟨h,i,o,ext,val,hit,path⟩ := live
    refine ⟨h,.undef,[.object i],⟨.inr ext,trivial,?_⟩,i,i,o,0,rfl,hit,path⟩
    intro v mem; cases List.mem_singleton.mp mem; exact val
  · rintro h r _ ⟨i,j,o,n,rfl,hit,path⟩
    let s : World := ⟨h,[Env.params ["box"] [.object i]],r⟩
    obtain ⟨a,u,get,post,_,_⟩ := read_ok.invoke (s := s) (id := 1)
      (args := []) (r := .object i) rfl rfl ⟨rfl,i,o,n,rfl,hit⟩
    obtain ⟨rfl,firstWrite⟩ := post i o n rfl hit
    have read := Runs.getter (s := s) (m := m) hit.ordinary path.1 (j := j)
      (k := field) (e := true) (c := true) (setter := some 2) path.2 get
    have ne : field ≠ storage := by decide
    have now : Slot u.heap i (o.put storage (data (n+1))) (n+1) := by
      rw [firstWrite]; exact hit.after _
    have path' : Path u.heap i j := by
      rw [firstWrite]
      exact ⟨(hit.keepBarrier _ ne path.2).trans path.1,hit.keepPath _ ne path.2⟩
    obtain ⟨b,t,set,post',_,_⟩ := write_ok.invoke (s := u) (id := 2)
      (args := [big (n+1)]) (r := .object i) rfl rfl ⟨i,_,n+1,n+1,rfl,now,rfl⟩
    obtain ⟨rfl,secondWrite⟩ := post' i _ (n+1) (n+1) rfl now rfl
    have write := Runs.setter (s := u) (m := m) now.ordinary path'.1 (j := j)
      (k := field) (e := true) (c := true) (g := some 1) path'.2 set
    have base : Runs (guarded m contracts) (eval m (.ident "box")) s (.ok (.object i)) s :=
      .localValue rfl
    refine ⟨.ok (big n),t,Runs.returned ?_,i,j,o,n,rfl,hit,path,rfl,?_,?_,?_⟩
    · exact Runs.updateBig (base.memberRef field) .done read.readReference write.writeReference
    · rw [secondWrite]
      exact ⟨(now.keepBarrier _ ne path'.2).trans path'.1,now.keepPath _ ne path'.2⟩
    · intro p diff
      rw [secondWrite]
      refine ((now.frame _).1 p diff).trans ?_
      rw [firstWrite]
      exact (hit.frame _).1 p diff
    · rw [secondWrite]
      refine ⟨_,now.after _,rfl,rfl,?_⟩
      intro q diff
      exact ((now.frame _).2.1 q diff).trans ((hit.frame _).2.1 q diff)

theorem checked : Verified m contracts :=
  ⟨(by intro h; cases h), (by decide +kernel),
    .cons read_ok (.cons write_ok (.cons bump_ok .nil))⟩

end UserProof
