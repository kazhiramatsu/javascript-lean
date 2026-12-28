import Test262RegExpShieldRealm
import ObjectToDescriptor

/-! Convert the actual get/set descriptor literal in order. Both
functions close over the current iteration and throw a Test262Error.
The only observed behavior of that error in this projection is abrupt
completion. The loop index and the message suffix never escape. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpShield
open Objects
open Objects.RegExpShield (access descriptor)
open StringScripts (World State proto)
open PrimitiveHome (key)
open RegExpIterator (functionPrototype)
open RegExpMatch (resolve Resolved resolved)
open Assign (indexKey)

def getterId (h : World) := h.nodes.length+1
def setterId (h : World) := h.nodes.length+2
def literal (h : World) := proto 0
  [(key "get",.fresh (.object (getterId h))),(key "set",.fresh (.object (setterId h)))]

def fn := proto functionPrototype
def reserve (h : World) := (((h.allocate (literal h)).2.allocate fn).2.allocate fn).2

theorem allocated (h : World) :
    h.node h.nodes.length = none ∧ (reserve h).node h.nodes.length = some (literal h) ∧
    (reserve h).node (getterId h) = some fn ∧ (reserve h).node (setterId h) = some fn := by
  let a := (h.allocate (literal h)).2
  have first : a.nodes.length = getterId h := by
    change (h.nodes ++ [literal h]).length = _
    rw [List.length_append];rfl
  have second : (a.allocate fn).2.nodes.length = setterId h := by
    change (a.nodes ++ [fn]).length = _
    rw [List.length_append,first];rfl
  refine ⟨h.allocate_fresh (literal h),Heap.allocate_preserves
    (Heap.allocate_preserves (h.node_allocate (literal h)) fn) fn,?_,?_⟩
  · rw [← first];exact Heap.allocate_preserves (a.node_allocate fn) fn
  · rw [← second];exact Heap.node_allocate ..

def hooks (h : World) : Properties.Hooks State :=
  ⟨StringScripts.getter,fun _ f => f == getterId h || f == setterId h⟩

def converted (h : World) :=
  Properties.toDescriptor (hooks h) (reserve h) 3 (.object h.nodes.length)

def Equipped (h : World) :=
  Properties.Converts (hooks h) h.nodes.length 3 (reserve h) {} Properties.order
    (.normal (access (getterId h) (setterId h)),reserve h)

theorem fetched (ok : Properties.Fetch (hooks h) i fuel t d f out)
    (eq : out = (.normal next,u)) : u = t := by
  cases ok with
  | skip => cases eq;rfl
  | @read hit result has read =>
    obtain ⟨reply,v⟩ := result
    cases reply with
    | typeError | throwValue => cases eq
    | normal value =>
      have frame := RegExpExecReuse.preserved_read read
      subst v
      rw [Properties.consume] at eq
      split at eq <;> cases eq
      rfl

theorem preserved (ok : Properties.Converts (hooks h) i fuel t d fields out)
    (eq : out = (.normal next,u)) : u = t := by
  induction ok with
  | invalid | abrupt => cases eq
  | done => rw [Properties.finish] at eq;split at eq <;> cases eq;rfl
  | next hit _ ih => exact (ih eq).trans (fetched hit rfl)

theorem conversion (ok : converted h = some (.normal d,u)) :
    u = reserve h :=
  preserved (Properties.convert_iff.mp ok) rfl

def define (i : Nat) (h : World) : Option World := do
  if resolve h definePath && (StringFlags.builtin (getterId h)).isNone &&
      (StringFlags.builtin (setterId h)).isNone && decide (i < Arrays.maxLength) then
    let (.normal d,u) ← converted h | none
    if d = access (getterId h) (setterId h) then
      let o ← u.node 1
      if o.extensible && (o.own (indexKey i)).isNone && Arrays.lengthOf o = some (i,true) then
        let after ← Arrays.element o i true (indexKey i) d
        return u.setNode 1 after
  none

def Trap (g s : ObjectId) :=
  StringFlags.builtin g = none ∧ StringFlags.builtin s = none

theorem armed (ok : Trap g s) (frame : RegExpTemplate.Frame)
    (receiver value : Objects.Value) (h : World) :
    (RegExpTemplate.native frame).getter g receiver [] h = StringScripts.raiseError h ∧
    (RegExpTemplate.native frame).setter s receiver [value] h = StringScripts.raiseError h := by
  refine ⟨?_,rfl⟩
  change StringFlags.getter frame.scope g receiver [] h = _
  rw [StringFlags.getter,ok.1]
  rfl

structure Defined (i : Nat) (h t : World) : Prop where
  path : Resolved h definePath
  descriptorRead : Equipped h
  callbacks : Trap (getterId h) (setterId h)
  installed : ∃ o a, (reserve h).node 1 = some o ∧
    Arrays.lengthOf o = some (i,true) ∧
    Arrays.Element o i true (indexKey i) (access (getterId h) (setterId h)) a ∧
    t = (reserve h).setNode 1 a ∧ t.node 1 = some a ∧
    a.own (indexKey i) = some (descriptor (getterId h) (setterId h)) ∧
    Arrays.lengthOf a = some (i+1,true) ∧
    ∀ k, k ≠ indexKey i → k ≠ Assign.lengthKey → a.own k = o.own k

theorem vacant {x : Option α} (ok : x.isNone = true) : x = none := by
  cases x with
  | none => rfl
  | some => cases ok

theorem defined (ok : define i h = some t) : Defined i h t := by
  unfold define at ok
  split at ok
  next checks =>
    obtain ⟨before,small⟩ := Bool.and_eq_true_iff.mp checks
    obtain ⟨first,setter⟩ := Bool.and_eq_true_iff.mp before
    obtain ⟨refs,getter⟩ := Bool.and_eq_true_iff.mp first
    obtain ⟨⟨result,u⟩,converted,more⟩ := Assign.bind_some_iff.mp ok
    cases result with
    | typeError | throwValue => cases more
    | normal d =>
      have eq := conversion converted
      subst u
      dsimp only at more
      split at more
      next equal =>
        subst d
        obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp more
        split at rest
        next good =>
          obtain ⟨both,length⟩ := Bool.and_eq_true_iff.mp good
          obtain ⟨ext,empty⟩ := Bool.and_eq_true_iff.mp both
          obtain ⟨a,slot,done⟩ := Assign.bind_some_iff.mp rest
          cases done
          have size := of_decide_eq_true length
          have facts := Objects.RegExpShield.array_slot ext (vacant empty) size
            (of_decide_eq_true small) slot
          exact ⟨resolved refs,Properties.convert_iff.mp converted,⟨vacant getter,vacant setter⟩,o,a,
            node,size,Arrays.element_iff.mp slot,rfl,Heap.node_setNode node a,facts⟩
        next => cases rest
      next => cases more
  next => cases ok

theorem Defined.frame (ok : Defined n h t) (original : h.node j = some old)
    (other : j ≠ 1) : t.node j = some old := by
  obtain ⟨_,_,_,_,_,eq,_⟩ := ok.installed
  rw [eq,Heap.node_setNode_other _ other]
  exact Heap.allocate_preserves (Heap.allocate_preserves (Heap.allocate_preserves original _) _) _

theorem Defined.prior (ok : Defined n h t) (old : h.node 1 = some b)
    (small : n < Arrays.maxLength) (less : j < n) :
    ∃ a, t.node 1 = some a ∧ a.own (indexKey j) = b.own (indexKey j) := by
  obtain ⟨o,a,first,_,_,_,after,_,_,frame⟩ := ok.installed
  have start : (reserve h).node 1 = some b :=
    Heap.allocate_preserves (Heap.allocate_preserves (Heap.allocate_preserves old _) _) _
  rw [start] at first
  cases first
  have idx := Arrays.indexKey_parses (Nat.lt_trans less small)
  refine ⟨a,after,frame _ ?_ (Arrays.index_ne_length idx)⟩
  intro same
  rw [same,Arrays.indexKey_parses small] at idx
  exact Nat.ne_of_lt less (Option.some.inj idx.symm)

end JsProof.Test262.RegExpShield
