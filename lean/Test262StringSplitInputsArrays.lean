import Test262StringSplitInputsCall

/-! Both the split result and the expected literal allocate fresh
arrays. Compare dense UTF-16 strings with actual length and own slots. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.StringSplitInputs
open Objects
open Values (Text Datum Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open StringSplit (Dense dense Applied applied)

def allocate (h : World) (xs : List Text) : Option (ObjectId × World) := do
  let o ← Arrays.literal (some 1) (StringSplit.slots xs)
  return h.allocate o

def Allocated (h : World) (xs : List Text) (i : ObjectId) (t : World) :=
  ∃ o, Arrays.literal (some 1) (StringSplit.slots xs) = some o ∧ h.allocate o = (i,t) ∧
    h.node i = none ∧ t.node i = some o ∧ Dense o xs

theorem allocated (ok : allocate h xs = some (i,t)) : Allocated h xs i t := by
  obtain ⟨o,built,done⟩ := Assign.bind_some_iff.mp ok
  cases done
  exact ⟨o,built,rfl,h.allocate_fresh o,h.node_allocate _,dense built⟩

def expected (p : Program) (row : Row) := row.expected.map (Term.eval p.subject)

def observe (p : Program) (r : Row) (h : World) (xs : List Text) : Option World := do
  let (_,u) ← allocate h xs
  guard (resolve u (expectedRefs p r.expected))
  let (_,t) ← allocate u (expected p r)
  guard (decide (xs = expected p r))
  return t

def Compared (p : Program) (r : Row) (h : World) (xs : List Text) (t : World) :=
  ∃ i u j, Allocated h xs i u ∧ Resolved u (expectedRefs p r.expected) ∧
    Allocated u (expected p r) j t ∧ xs = expected p r ∧ i ≠ j ∧
    ∃ a b, t.node i = some a ∧ t.node j = some b ∧ Dense a xs ∧ Dense b xs

theorem compared (ok : observe p r h xs = some t) : Compared p r h xs t := by
  obtain ⟨⟨i,u⟩,left,a⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,seen,b⟩ := Assign.bind_some_iff.mp a
  obtain ⟨⟨j,v⟩,right,c⟩ := Assign.bind_some_iff.mp b
  obtain ⟨_,equal,done⟩ := Assign.bind_some_iff.mp c
  cases done
  have same := of_decide_eq_true (GeneratorMeta.guarded equal)
  have first := allocated left
  have second := allocated right
  refine ⟨i,u,j,first,resolved (GeneratorMeta.guarded seen),second,same,?_⟩
  obtain ⟨a,_,_,_,node,slots⟩ := first
  obtain ⟨b,_,alloc,fresh,next,target⟩ := second
  have ne : i ≠ j := by
    intro eq
    rw [eq,fresh] at node
    cases node
  rw [← same] at target
  cases alloc
  exact ⟨ne,_,_,Heap.allocate_preserves node _,next,slots,target⟩

end JsProof.Test262.StringSplitInputs
