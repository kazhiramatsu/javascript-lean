import ObjectIntlListParts
import ObjectIntlOptions

/-!
FormatListToParts. Reserve ArrayCreate(0) before allocating result
records. No callback occurs during creation. The final array view
uses a simultaneous update of its own dense data descriptors and length.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.ListParts
open Options (field ascii)
open Values (Text)

def Part.kind : Part → Text
  | .literal _ => ascii "literal"
  | .element _ => ascii "element"

def record (objProto : ObjectId) (p : Part) : Object :=
  {prototype:=some objProto, properties:=[
    (field "type",.fresh (.primitive (.text p.kind))),
    (field "value",.fresh (.primitive (.text p.value)))]}

variable {S : Type}

def fill (objProto : ObjectId) : Parts → Heap S → List Value × Heap S
  | [],h => ([],h)
  | p::ps,h =>
    let (id,t) := h.allocate (record objProto p)
    let (out,u) := fill objProto ps t
    (.object id::out,u)

inductive Wrote (objProto : ObjectId) : Parts → Heap S → List Value → Heap S → Prop where
  | empty : Wrote objProto [] h [] h
  | next {id : ObjectId} (fresh : h.node id = none) (new : h.allocate (record objProto p) = (id,t))
      (tail : Wrote objProto ps t xs u) : Wrote objProto (p::ps) h (.object id::xs) u

theorem wrote (proto : ObjectId) (ps : Parts) (h : Heap S) :
    Wrote proto ps h (fill proto ps h).1 (fill proto ps h).2 := by
  induction ps generalizing h with
  | nil => exact .empty
  | cons p ps ih => exact .next (Heap.allocate_fresh h (record proto p)) rfl (ih _)

variable {proto i : ObjectId} {ps : Parts} {xs : List Value} {h u : Heap S} {o : Object}

theorem Wrote.kept (observed : Wrote proto ps h xs u) (old : h.node i = some o) :
    u.node i = some o := by
  induction observed with
  | empty => exact old
  | next _ eq _ ih =>
    cases eq
    exact ih (Heap.allocate_preserves old _)

theorem Wrote.size (observed : Wrote proto ps h xs u) :
    xs.length = ps.length := by
  induction observed with
  | empty => rfl
  | next _ _ _ ih => exact congrArg Nat.succ ih

def blank (arrayProto : ObjectId) := Arrays.build (some arrayProto) 0 []
def packed (arrayProto : ObjectId) (xs : List Value) :=
  Arrays.build (some arrayProto) xs.length (xs.map some)

def create (objProto arrayProto : ObjectId) (h : Heap S) (ps : Parts) :
    Option (Outcome S Value) :=
  if ps.length ≤ Arrays.maxLength then
    let (id,t) := h.allocate (blank arrayProto)
    let (out,u) := fill objProto ps t
    some (.normal (.object id),u.setNode id (packed arrayProto out))
  else none

theorem created (objProto arrayProto : ObjectId) {h : Heap S} {ps : Parts}
    (small : ps.length ≤ Arrays.maxLength) :
    ∃ xs u, Wrote objProto ps (h.allocate (blank arrayProto)).2 xs u ∧
      Arrays.literal (some arrayProto) (xs.map some) = some (packed arrayProto xs) ∧
      h.node h.nodes.length = none ∧
      let id := h.nodes.length
      let t := u.setNode id (packed arrayProto xs)
      create objProto arrayProto h ps = some (.normal (.object id),t) ∧
      t.node id = some (packed arrayProto xs) := by
  have trace := wrote objProto ps (h.allocate (blank arrayProto)).2
  refine ⟨_,_,trace,?_,Heap.allocate_fresh _ (blank arrayProto),?_,Heap.node_setNode
    (trace.kept (Heap.node_allocate _ _)) _⟩
  · have le := trace.size.symm ▸ small
    rw [Arrays.literal,List.length_map,ite_eq_left le]
    rfl
  · rw [create,ite_eq_left small];rfl

theorem Wrote.log (p : Wrote proto ps h xs u) : u.extra = h.extra := by
  induction p with
  | empty => rfl
  | next _ step _ ih => cases step; exact ih

def Preserved (h u : Heap S) := u.extra = h.extra ∧
  ∀ i o, h.node i = some o → u.node i = some o

theorem completion (objProto arrayProto : ObjectId) {h : Heap S} {ps : Parts}
    (small : ps.length ≤ Arrays.maxLength) :
    ∃ t, create objProto arrayProto h ps = some (.normal (.object h.nodes.length),t) ∧
      Preserved h t ∧ h.node h.nodes.length = none ∧
      t.node h.nodes.length = some (packed arrayProto (fill objProto ps
        (h.allocate (blank arrayProto)).2).1) := by
  have trace := wrote objProto ps (h.allocate (blank arrayProto)).2
  have fresh : h.node h.nodes.length = none := Heap.allocate_fresh h (blank arrayProto)
  rw [create,ite_eq_left small]
  let slot := packed arrayProto (fill objProto ps (h.allocate (blank arrayProto)).2).1
  let t := (fill objProto ps (h.allocate (blank arrayProto)).2).2
  refine ⟨t.setNode h.nodes.length slot,rfl,⟨trace.log,?_⟩,fresh,
    Heap.node_setNode (trace.kept (Heap.node_allocate _ _)) _⟩
  intro i o old
  have ne : i ≠ h.nodes.length := by
    intro eq
    rw [eq,fresh] at old
    cases old
  rw [Heap.node_setNode_other _ ne]
  exact trace.kept (Heap.allocate_preserves old _)

end JsProof.Objects.Intl.ListParts
