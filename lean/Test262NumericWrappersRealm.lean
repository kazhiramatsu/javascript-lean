import Test262NumericPrefix
import Test262BoxedRealm
import Test262NumberText

/-!
A projection of the pristine realm onto the Boolean, Number and String
families. Only identity constructor conversions of matching primitives
are accepted. Allocation uses a new object and its own internal slot.
All non-index reads used here go through the ordinary prototype path.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericWrappers
open JsProof.Values JsProof.Objects
open NumericPrefix (V Op Policy Expected)
open BoxedBrand (Family World)

-- Constructor lookup must be an own data property with the expected
-- identity. String exotic index lookup is outside this key projection.
def load (h : World) (i : ObjectId) (key : Key) : Option ObjectId := do
  let some hit ← search h i key 1 | none
  let .data (.object j) .. := hit.descriptor | none
  return j

theorem load_ok (ok : load h i k = some j) (call : Calls BoxedBrand.State) :
    Get call h i k (.object i) 1 (.normal (.object j),h) := by
  obtain ⟨hit,look,rest⟩ := Assign.bind_some_iff.mp ok
  cases hit with
  | none => cases rest
  | some f =>
    obtain ⟨owner,d⟩ := f
    cases d with
    | accessor => cases rest
    | data v w e c =>
      cases v with
      | primitive | symbol => cases rest
      | object id =>
        cases rest
        exact ⟨_,search_iff.mpr look,.data⟩

def Installed (h : World) (f : Family) :=
  load h 1 (PrimitiveHome.key f.name) = some f.ctor ∧
  load h f.ctor (PrimitiveHome.key "prototype") = some f.proto

instance installed (h : World) (f : Family) : Decidable (Installed h f) := by
  unfold Installed
  infer_instance

theorem initial_install (f : Family) : Installed BoxedBrand.initial f := by
  cases f <;> exact ⟨rfl,rfl⟩

def wrapper (f : Family) : Object := {prototype := some f.proto}

def allocate (h : World) (f : Family) (d : Datum) : V × World :=
  let (i,t) := h.allocate (wrapper f)
  (.object i,{t with extra := {t.extra with slots := (i,d)::t.extra.slots}})

inductive Argument where
  | raw (d : Datum)
  | box (f : Family) (d : Datum)
  deriving Repr,DecidableEq,Lean.ToExpr

def prepare (h : World) : Argument → Option (V × World)
  | .raw d => some (.primitive d,h)
  | .box f d => if f.accepts d = true ∧ Installed h f then some (allocate h f d) else none

inductive Prepared (h : World) : Argument → V → World → Prop where
  | raw (d : Datum) : Prepared h (.raw d) (.primitive d) h
  | box (same : f.accepts d = true) (installed : Installed h f) :
      Prepared h (.box f d) (allocate h f d).1 (allocate h f d).2

theorem prepared_iff : prepare h a = some (v,t) ↔ Prepared h a v t := by
  constructor
  · intro ok
    cases a with
    | raw => cases ok;exact .raw _
    | box f d =>
      rw [prepare] at ok
      split at ok
      next yes =>
        obtain ⟨ev,et⟩ := Prod.mk.inj (Option.some.inj ok)
        rw [← ev,← et]
        exact .box yes.1 yes.2
      next => cases ok
  · intro ok
    cases ok with
    | raw => rfl
    | box same inst => rw [prepare,ite_eq_left (And.intro same inst)]

structure Fresh (h : World) (f : Family) (d : Datum) (i : ObjectId) (t : World) : Prop where
  absent : h.node i = none
  stores : t.node i = some (wrapper f)
  slot : BoxedBrand.ThisValue f t.extra.slots (.object i) d
  old : ∀ {j o}, h.node j = some o → t.node j = some o
  linked : BoxedBrand.Reads h 1 f.name f.ctor
  prototype : BoxedBrand.Reads h f.ctor "prototype" f.proto

theorem Prepared.fresh (wrapped : Prepared h (.box f d) v t) :
    ∃ i, v = .object i ∧ Fresh h f d i t := by
  cases wrapped with
  | box same inst =>
    refine ⟨_,rfl,Heap.allocate_fresh h (wrapper f),Heap.node_allocate h (wrapper f),?_,
      fun ok => Heap.allocate_preserves ok (wrapper f),load_ok inst.1,load_ok inst.2⟩
    exact .boxed (BoxedBrand.private_slot _ _ _) same

theorem Fresh.distinct (a : Fresh h f x i t) (b : Fresh t g y j u) : i ≠ j := by
  intro e
  cases e
  cases a.stores.symm.trans b.absent

end JsProof.Test262.NumericWrappers
