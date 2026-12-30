import ObjectIntlRelativeParts

/-!
A callback-free final-state view of FormatRelativeTimeToParts.
Reserve the array identity, allocate successive distinct ordinary
part objects and retain the observable dense prefix. No intervening
access can observe partially initialized arrays.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Relative
open ArrayCallback.Dense (buffer)

def refs : Nat → List Part → List Value
  | _,[] => []
  | i,_::ps => .object i :: refs (i+1) ps

theorem size (i : Nat) (ps : List Part) : (refs i ps).length = ps.length := by
  induction ps generalizing i with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ (ih _)

def write (h : Memory) : List Part → Memory
  | [] => h
  | p::ps => write (h.allocate p.view).2 ps

def preserves (h t : Memory) := ∀ {i o}, h.node i = some o → t.node i = some o

theorem write_preserves (h : Memory) (ps : List Part) : preserves h (write h ps) := by
  induction ps generalizing h with
  | nil => exact fun hit => hit
  | cons _ _ ih => exact fun hit => ih _ (Heap.allocate_preserves hit _)

inductive Cells (h : Memory) : List Value → List Part → Prop where
  | nil : Cells h [] []
  | cons : h.node i = some p.view → Cells h vs ps → Cells h (.object i :: vs) (p::ps)

theorem writes (h : Memory) (ps : List Part) :
    Cells (write h ps) (refs h.nodes.length ps) ps := by
  induction ps generalizing h with
  | nil => exact .nil
  | cons p ps ih =>
    refine .cons (write_preserves _ ps (Heap.node_allocate h p.view)) ?_
    have rest := ih (h.allocate p.view).2
    have len : (h.allocate p.view).2.nodes.length = h.nodes.length + 1 :=
      List.length_append
    rw [len] at rest
    exact rest

theorem Cells.keep {h t : Memory} {vs ps} (live : Cells h vs ps)
    (old : preserves h t) : Cells t vs ps := by
  induction live with
  | nil => exact .nil
  | cons hit _ ih => exact .cons (old hit) ih

def storeArray (h : Memory) (ps : List Part) :=
  (h.allocate (buffer (some 1) (refs (h.nodes.length + 1) ps))).2

def build (h : Memory) (ps : List Part) := write (storeArray h ps) ps

theorem build_preserves (h : Memory) (ps : List Part) : preserves h (build h ps) :=
  fun hit => write_preserves _ ps (Heap.allocate_preserves hit _)

structure Built (h : Memory) (a : ObjectId) (vs : List Value) (ps : List Part) : Prop where
  array : h.node a = some (buffer (some 1) vs)
  rows : Cells h vs ps
  length : vs.length = ps.length

theorem built (h : Memory) (ps : List Part) :
    Built (build h ps) h.nodes.length (refs (h.nodes.length+1) ps) ps := by
  refine ⟨write_preserves _ ps (Heap.node_allocate h _),?_,size ..⟩
  have cells := writes (storeArray h ps) ps
  have len : (storeArray h ps).nodes.length = h.nodes.length+1 := List.length_append
  rw [len] at cells
  exact cells

theorem Built.keep {h t : Memory} {a vs ps} (live : Built h a vs ps) (old : preserves h t) :
    Built t a vs ps := ⟨old live.array,live.rows.keep old,live.length⟩

theorem separate (h : Memory) (ps : List Part) :
    h.nodes.length < (build h ps).nodes.length :=
  Heap.node_lt (built h ps).array

end JsProof.Objects.Intl.Relative
