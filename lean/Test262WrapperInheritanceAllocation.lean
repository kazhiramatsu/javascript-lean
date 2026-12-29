import Test262WrapperInheritanceRealm

/-! Direct construction with the intrinsic itself as NewTarget.
A fresh object links to the prototype and owns no data properties.
The private slot is observable only through brand-aware operations. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.WrapperInheritance
open Objects
open Values (Datum Number)
open BoxedBrand (State World Reads slot ThisValue)

def create (h : World) (w : Wrapper) (d : Datum) : ObjectId × World :=
  let (i,t) := h.allocate (Boxing.blank w.proto)
  (i,{t with extra := {h.extra with slots := (i,d)::h.extra.slots}})

structure Made (h : World) (w : Wrapper) (d : Datum) (i : ObjectId) (t : World) : Prop where
  fresh : Boxing.New h (Boxing.blank w.proto) i t
  tagged : ThisValue w.family t.extra.slots (.object i) d
  preserves : ∀ j, j ≠ i → slot t.extra.slots j = slot h.extra.slots j

theorem created (h : World) (w : Wrapper) (d : Datum) (valid : w.family.accepts d = true) :
    Made h w d (create h w d).1 (create h w d).2 := by
  let obj := Boxing.blank w.proto
  refine ⟨⟨rfl,h.allocate_fresh obj,h.node_allocate obj,
    fun _ _ node => Heap.allocate_preserves node obj⟩,
    .boxed (BoxedBrand.private_slot _ _ _) valid,?_⟩
  intro j ne
  have different : h.nodes.length ≠ j := Ne.symm ne
  change slot ((h.nodes.length,d) :: h.extra.slots) j = _
  rw [BoxedBrand.slot,List.find?_cons,show (h.nodes.length == j) = false from
    decide_eq_false different]
  rfl

theorem constructed (h : World) (w : Wrapper) (n : Option Nat) :
    ∃ i t, create h w (w.input n) = (i,t) ∧ Made h w (w.input n) i t :=
  ⟨_,_,rfl,created h w _ (by cases w <;> rfl)⟩

variable {h t u : World} {w v : Wrapper} {d e : Datum} {i j : ObjectId}

theorem distinct (a : Made h w d i t) (b : Made t v e j u) :
    i ≠ j ∧ ThisValue w.family u.extra.slots (.object i) d := by
  have ne := Boxing.fresh_twice a.fresh b.fresh
  refine ⟨ne,?_⟩
  cases a.tagged with
  | boxed hit ok => exact .boxed ((b.preserves _ ne).trans hit) ok

theorem no_properties (made : Made h w d i t) (k : Key) :
    IntrinsicOwn.Present t i k false := ⟨_,made.fresh.shape,rfl⟩

theorem parent (made : Made h w d i t) (r : Boxing.Realm State) :
    Lineage.objectGet r t (.object i) = some (.normal (.object w.proto),t) := by
  rw [Lineage.object_agrees]
  exact Lineage.direct_iff.mpr ⟨_,made.fresh.shape,rfl⟩

theorem inheritance {name : String} {fn : ObjectId}
    (made : Made h w d i t) (proto : t.node w.proto = some (home w))
    (data : (home w).own (PrimitiveHome.key name) = some (BoxedBrand.link fn)) :
    Reads t i name fn 2 ∧ Reads t w.proto name fn := by
  constructor
  · intro call
    exact ⟨_,.parent made.fresh.shape rfl rfl (.own proto data),.data⟩
  · exact fun _ => ⟨_,.own proto data,.data⟩

theorem observed (made : Made h w d i t) (proto : t.node w.proto = some (home w)) :
    Reads t i "valueOf" w.method.id 2 ∧
    BoxedBrand.invoke w.method t.extra.slots (.object i) [] = .normal (.primitive d) := by
  refine ⟨(inheritance made proto (name := "valueOf") (fn := w.method.id)
    (by cases w <;> rfl)).1,?_⟩
  have valid := made.tagged
  cases w with
  | numeric => exact BoxedBrand.branded (m := .numberValue) valid []
  | boolean => exact BoxedBrand.branded (m := .booleanValue) valid []

end JsProof.Test262.WrapperInheritance
