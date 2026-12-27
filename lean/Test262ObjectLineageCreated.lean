import Test262ObjectLineage
import ObjectLineageErrors

/-!
The fresh identity and original internal prototype survive every
supported descriptor installation. This includes an own data key named
"prototype". Boxing an empty properties source may allocate another
object but cannot overwrite the result or any older object.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLineage
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
variable {base h t : World} {i : ObjectId} {proto : Option ObjectId} {v : V}

def Fresh (base : World) (i : ObjectId) (proto : Option ObjectId) (t : World) : Prop :=
  ∃ o, o.prototype = proto ∧ Boxing.New base o i t

theorem Fresh.kept (made : Fresh base i proto h) (frame : Lineage.Kept h t) :
    Fresh base i proto t := by
  obtain ⟨o,p,first,absent,found,older⟩ := made
  exact ⟨o,p,first,absent,frame _ _ found,fun j old node => frame j old (older j old node)⟩

theorem descriptor_prototype {old next : Object} {k : Key} {d : Properties.Fields}
    (defined : Properties.define old k d = some next) : next.prototype = old.prototype := by
  obtain ⟨desc,_,rfl⟩ := Properties.define_iff.mp defined
  rw [Properties.install]
  split <;> rfl

theorem Fresh.defined {o next : Object} {k : Key} {d : Properties.Fields}
    (made : Fresh base i proto h) (found : h.node i = some o)
    (defined : Properties.define o k d = some next) : Fresh base i proto (h.setNode i next) := by
  obtain ⟨old,p,first,absent,hit,older⟩ := made
  cases Option.some.inj (found.symm.trans hit)
  refine ⟨next,(descriptor_prototype defined).trans p,first,absent,Heap.node_setNode found next,?_⟩
  intro j obj node
  have different : j ≠ i := by
    intro same
    subst j
    rw [absent] at node
    cases node
  rw [Heap.node_setNode_other h different]
  exact older j obj node

theorem Fresh.defined_all {table keys} (made : Fresh base i proto h)
    (defined : defineFields table h i keys = some t) : Fresh base i proto t := by
  induction keys generalizing h with
  | nil => cases defined; exact made
  | cons k tail ih =>
    rw [defineFields] at defined
    obtain ⟨⟨_,d⟩,_,defined⟩ := unpack defined
    obtain ⟨old,found,defined⟩ := unpack defined
    obtain ⟨next,wrote,defined⟩ := unpack defined
    exact ih (made.defined found wrote) defined

def emptySource (h : World) (i : ObjectId) (v : V) : ResultOf := do
  let converted ← Lineage.coerce realm h v
  converted.bind fun source t => do
    let o ← t.node source
    guard (!o.properties.any (fun pair => pair.2.enumerable))
    return (.normal (.object i),t)

theorem Fresh.empty {input} (made : Fresh base i proto h)
    (ok : emptySource h i input = some (.normal v,t)) :
    v = .object i ∧ Fresh base i proto t := by
  rw [emptySource] at ok
  rcases Lineage.coercion_cases realm h input with ⟨_,ran⟩ | unsupported | ⟨j,u,ran,frame⟩
  · rw [ran] at ok
    cases ok
  · rw [unsupported] at ok
    cases ok
  · rw [ran] at ok
    change (do
      let o ← u.node j
      guard (!o.properties.any (fun pair => pair.2.enumerable))
      return (Objects.Completion.normal (Objects.Value.object i),u)) = _ at ok
    obtain ⟨_,_,ok⟩ := unpack ok
    obtain ⟨_,_,ok⟩ := unpack ok
    cases ok
    exact ⟨rfl,made.kept frame⟩

theorem Fresh.installed {arg} (made : Fresh base i proto h)
    (ok : install h i arg = some (.normal v,t)) :
    v = .object i ∧ Fresh base i proto t := by
  cases arg with
  | raw x =>
    cases x with
    | object _ => cases ok
    | symbol id => exact made.empty (input := .symbol id) ok
    | primitive x =>
      cases x with
      | undef => cases ok; exact ⟨rfl,made⟩
      | null => cases ok
      | flag x => exact made.empty (input := .primitive (.flag x)) ok
      | number x => exact made.empty (input := .primitive (.number x)) ok
      | text x => exact made.empty (input := .primitive (.text x)) ok
      | big x => exact made.empty (input := .primitive (.big x)) ok
  | data table =>
    rw [install] at ok
    obtain ⟨_,finished,ok⟩ := unpack ok
    cases ok
    exact ⟨rfl,made.defined_all finished⟩

theorem create_prototype {input arg}
    (ok : ordinaryCreate h input arg = some (.normal v,t)) :
    ∃ p, Prototypes.decode input = some p ∧ v = .object h.nodes.length ∧
      Fresh h h.nodes.length p t ∧
      Lineage.reflectGet t v = some (.normal input,t) := by
  rw [ordinaryCreate] at ok
  cases decode : Prototypes.decode input with
  | none => rw [decode] at ok; cases ok
  | some p =>
    rw [decode] at ok
    obtain ⟨_,_,ok⟩ := unpack ok
    let fresh : Object := {prototype := p}
    let allocated := (h.allocate fresh).2
    let s := {allocated with extra := {allocated.extra with created := h.nodes.length::allocated.extra.created}}
    have made : Fresh h h.nodes.length p s :=
      ⟨fresh,rfl,rfl,h.allocate_fresh fresh,h.node_allocate fresh,
        fun _ _ node => Heap.allocate_preserves node fresh⟩
    obtain ⟨rfl,kept⟩ := made.installed (arg := arg) ok
    refine ⟨p,rfl,rfl,kept,?_⟩
    obtain ⟨o,parent,newly⟩ := kept
    refine Lineage.direct_iff.mpr ⟨o,newly.shape,?_⟩
    rw [parent]
    cases input with
    | object _ => cases decode; rfl
    | symbol _ => cases decode
    | primitive x => cases x <;> cases decode; rfl
end JsProof.Test262.ObjectLineage
