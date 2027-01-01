import FlowTemporalAccessorStep

/-!
Split a script between any two rows, keeping both the pending lexical
slots and the already allocated Temporal objects in the intermediate
state. Getter reads allocate nothing and never advance the symbol supply.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalAccessorComposition
open Objects Objects.Temporal TemporalAccessor
open GeneratorMeta (V key)
open TopLevel (Env)
open TopLevel.Constants (Declared Pending Initialized)
open Projection (Scalar)
variable {S : Type} {w t u z : World S} {r : TemporalAccessor.Realm}
  {a : Row} {s : Site} {strict : Bool} {p : TemporalAccessor.Program}
  {sys : TemporalWorld.Machine S} {i : ObjectId} {v : Payload}
  {xs ys : List Row} {e f g : Env} {x : String} {k : Key} {global : Object}

open Flow.Counter

def rows (strict : Bool) (r : TemporalAccessor.Realm) (s : Site) (xs : List Row) :
    Code (State S) Unit :=
  Flow.Series.compile (step strict r s) xs

def Segment (strict : Bool) (r : TemporalAccessor.Realm) (s : Site) (xs : List Row)
    (w : World S) (e : Env) (t : World S) (f : Env) :=
  Trace (rows strict r s xs) (e,w) () (f,t)

theorem append :
    Segment strict r s (xs ++ ys) w e t f ↔
    ∃ u g, Segment strict r s xs w e u g ∧ Segment strict r s ys u g t f :=
  Flow.Series.trace_append.trans
    ⟨fun ⟨⟨_,_⟩,first,next⟩ => ⟨_,_,first,next⟩,
     fun ⟨_,_,first,next⟩ => ⟨(_, _),first,next⟩⟩

theorem fresh (h : Step strict r s a w t e f i) :
    w.extendsHeap t ∧ f.target = e.target ∧ i = w.heap.nodes.length ∧
    t.heap.nodes.length = w.heap.nodes.length + 1 ∧ t.symbol = w.symbol := by
  obtain ⟨v,_,create,made,_⟩ := h.allocated
  refine ⟨made.2.2.2.2.2.2,retained h.binding,?_⟩
  rw [World.create,made.1] at create
  cases create
  refine ⟨rfl,?_,rfl⟩
  simp only [World.push,Heap.allocate,List.length_append,List.length_singleton]

theorem series_iff (live : Live r s w) :
    Segment strict r s xs w e t f ↔ Runs strict r s xs w e t f := by
  induction xs generalizing w e with
  | nil =>
    exact ⟨fun run => (by cases trace_iff.mp run; exact .nil),
      fun exec => by cases exec; exact trace_iff.mpr .done⟩
  | cons a xs ih =>
    change Trace (seq (step strict r s a) (rows strict r s xs)) _ _ _ ↔ _
    rw [seq_iff]
    constructor
    · rintro ⟨⟨g,u⟩,one,more⟩
      obtain ⟨_,head⟩ := (step_iff live).mp one
      exact .cons head ((ih (live.later (fresh head).1)).mp more)
    · intro h
      cases h with
      | cons head rest =>
        exact ⟨(_,_),(step_iff live).mpr ⟨_,head⟩,
          (ih (live.later (fresh head).1)).mpr rest⟩

theorem extent (exec : Runs strict r s xs w e t f) :
    w.extendsHeap t ∧ f.target = e.target ∧
      t.heap.nodes.length = w.heap.nodes.length + xs.length ∧ t.symbol = w.symbol := by
  induction exec with
  | nil => exact ⟨World.unchanged _,rfl,rfl,rfl⟩
  | cons head _ ih =>
    obtain ⟨heaped,const,_,count,symbol⟩ := fresh head
    refine ⟨World.append heaped ih.1,ih.2.1.trans const,?_,ih.2.2.2.trans symbol⟩
    rw [ih.2.2.1,count,List.length_cons,Nat.add_assoc,Nat.add_comm 1]

end JsProof.Test262.TemporalAccessorComposition
