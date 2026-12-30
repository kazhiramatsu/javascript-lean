import ObjectIntlDurationRows

/-!
Read type, value and unit from the completed heap. An absent unit has both a failed HasProperty and an undefined Get. The two arrays and their corresponding record objects have distinct identities.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration.Render
namespace Rows
open Options (field)
open ArrayJoin (item)
open Assign (lengthKey indexKey)
open ListParts (packed blank Preserved Seen)
variable {S : Type} {h t u : Heap S} {ps : Bucket} {i a b : ObjectId}

structure Entry (u : Heap S) (i j : ObjectId) (n : Nat) (p : DisplayPart) : Prop where
  own : ∃ o, u.node i = some o ∧ o.own (indexKey n) = some (.fresh (.object j))
  get : Seen u i (indexKey n) (.object j)
  node : u.node j = some (record p)
  kind : Seen u j (field "type") (.primitive (.text p.kind))
  text : Seen u j (field "value") (.primitive (.text p.value))
  option : ResultField.Visible u j "unit" (unitEntry p)

structure Viewed (h u : Heap S) (i : ObjectId) (ps : Bucket) : Prop where
  array : ∃ xs, u.node i = some (packed 1 xs)
  length : Seen u i lengthKey (.primitive (.number (.ofNat ps.length)))
  all : ∀ n p, item ps n = some p → ∃ j, h.node j = none ∧ j ≠ i ∧ Entry u i j n p

theorem viewed (h0 : h.node 0 = some {}) (small : ps.length ≤ Arrays.maxLength)
    (done : Created h ps i t) (more : Preserved t u) : Viewed h u i ps := by
  obtain ⟨no,kept,⟨xs,before,w,_,rfl,slot⟩,rfl⟩ := done
  have root := more.2 0 {} (kept.2 0 {} h0)
  have array := more.2 _ _ slot
  refine ⟨⟨_,array⟩,?_,?_⟩
  · have size : (packed 1 xs).own lengthKey = some (Arrays.lengthDesc ps.length true) := by
      rw [← w.size]; rfl
    exact fun _ => ⟨_,.own array size,.data⟩
  · intro n p hit
    obtain ⟨j,lookup,fresh,new⟩ := w.fresh hit
    have ne : j ≠ h.nodes.length := by
      intro bad;rw [bad] at fresh
      have seen : (h.allocate (blank 1)).2.node h.nodes.length = some (blank 1) :=
        Heap.node_allocate h (blank 1)
      rw [seen] at fresh;cases fresh
    have old : h.node j = none := by
      cases eq : h.node j with
      | none => rfl
      | some o => rw [Heap.allocate_preserves eq _] at fresh;cases fresh
    have stayed := more.2 j _ ((Heap.node_setNode_other before ne (packed 1 xs)).trans new)
    exact ⟨j,old,ne,⟨_,array,ListParts.slot (w.size.symm ▸ small) lookup⟩,fun _ => ⟨_,.own array (ListParts.slot (w.size.symm ▸ small) lookup),.data⟩,
      stayed,fun _ => ⟨_,.own stayed (by rfl),.data⟩,fun _ => ⟨_,.own stayed (by rfl),.data⟩,
      ResultField.visible stayed rfl (unit p) root rfl rfl⟩

structure Both (h u : Heap S) (a b : ObjectId) (ps : Bucket) : Prop where
  distinct : a ≠ b
  created : ∃ t, Created h ps b t ∧ Created t ps a u
  length : Seen u a lengthKey (.primitive (.number (.ofNat ps.length))) ∧
    Seen u b lengthKey (.primitive (.number (.ofNat ps.length)))
  arrays : ∃ xs ys, u.node a = some (packed 1 xs) ∧ u.node b = some (packed 1 ys)
  pair : ∀ n p, item ps n = some p → ∃ x y, x ≠ y ∧ Entry u a x n p ∧ Entry u b y n p

theorem both (h0 : h.node 0 = some {}) (small : ps.length ≤ Arrays.maxLength) :
    ∃ u a b, Both h u a b ps := by
  obtain ⟨t,expected⟩ := create h small
  obtain ⟨u,actual⟩ := create t small
  have prior := viewed h0 small expected (show Preserved t t from ⟨rfl,fun _ _ => id⟩)
  have left := viewed (expected.preserve.2 _ _ h0) small actual
    (show Preserved u u from ⟨rfl,fun _ _ => id⟩)
  have right := viewed h0 small expected actual.preserve
  obtain ⟨xs,node⟩ := prior.array
  obtain ⟨ys,seen⟩ := left.array
  obtain ⟨zs,old⟩ := right.array
  refine ⟨u,_,_,?_,⟨_,expected,actual⟩,⟨left.length,right.length⟩,⟨_,_,seen,old⟩,?_⟩
  · intro bad
    have no := actual.fresh
    rw [bad,node] at no;cases no
  · intro n p hit
    obtain ⟨x,no,_,read⟩ := left.all n p hit
    obtain ⟨y,_,_,prev⟩ := prior.all n p hit
    obtain ⟨z,_,_,next⟩ := right.all n p hit
    have ne : x ≠ y := by
      intro eq;rw [eq,prev.node] at no;cases no
    obtain ⟨o,original,key⟩ := prev.own
    obtain ⟨v,updated,key'⟩ := next.own
    have e := actual.preserve.2 _ _ original
    rw [updated] at e
    cases e
    rw [key] at key'
    have eq : y = z := by cases key';rfl
    cases eq
    exact ⟨x,y,ne,read,next⟩

end Rows

end JsProof.Objects.Intl.Duration.Render
