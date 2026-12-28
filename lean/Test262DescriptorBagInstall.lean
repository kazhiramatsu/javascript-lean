import Test262DescriptorBagEffect

/-! A literal descriptor in this grammar has only own data fields,
whose expressions are evaluated before the call. Installation therefore
uses an actual partial descriptor. Plain assignments take the ordinary
Set path and must succeed in both modes. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorBag
open Objects
open Objects.Properties (Fields Applied define define_iff)

inductive Init where
  | data (body : Product) (visible : Bool) (configurable : Option Bool)
  | getter (body : Getter) (visible : Bool) (configurable : Option Bool)
  | write (body : Product)
  deriving Lean.ToExpr, Repr

structure Item where
  units : Values.Text
  init : Init
  deriving Lean.ToExpr, Repr

inductive Change where
  | property (fields : Fields)
  | assignment (value : V)

def register (h : Store) (b : Getter) : Store :=
  {(h.allocate callable).2 with
    extra := {h.extra with getters := (h.nodes.length,b) :: h.extra.getters}}

theorem registered (h : Store) (b : Getter) :
    h.node h.nodes.length = none ∧
    (register h b).node h.nodes.length = some callable ∧
    (register h b).extra.getters.lookup h.nodes.length = some b := by
  refine ⟨Heap.allocate_fresh h callable,Heap.node_allocate h callable,?_⟩
  change List.lookup h.nodes.length ((h.nodes.length,b) :: h.extra.getters) = some b
  rw [List.lookup,show (h.nodes.length == h.nodes.length) = true from Nat.beq_refl _]

def prepare (h : Store) : Init → Option (Change × Store)
  | .data b e c => do
    let (.normal v,t) := produce h b | none
    return (.property {value := some v,enumerable := some e,configurable := c},t)
  | .getter b e c =>
    let fields : Fields :=
      {getter := some (some h.nodes.length),enumerable := some e,configurable := c}
    some (.property fields,register h b)
  | .write b => do
    let (.normal v,t) := produce h b | none
    return (.assignment v,t)

def applyChange (h : Store) (i : ObjectId) (k : Key) : Change → Option Store
  | .property fields => do
    let o ← h.node i
    let updated ← define o k fields
    return h.setNode i updated
  | .assignment v => do
    let (.normal true,t) ← set invoke h i k v (.object i) h.nodes.length | none
    return t

inductive Changed (h : Store) (i : ObjectId) (k : Key) : Change → Store → Prop where
  | define : h.node i = some o → Applied o k fields updated →
      Changed h i k (.property fields) (h.setNode i updated)
  | assign : Set invoke h i k v (.object i) h.nodes.length (.normal true,t) →
      Changed h i k (.assignment v) t

theorem change_iff {h i k a t} :
    applyChange h i k a = some t ↔ Changed h i k a t := by
  constructor
  · intro ok
    cases a with
    | property d =>
      rw [applyChange] at ok
      obtain ⟨o,node,more⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨updated,step,eq⟩ := Assign.bind_some_iff.mp more
      cases eq
      exact .define node (define_iff.mp step)
    | assignment v =>
      rw [applyChange] at ok
      obtain ⟨⟨r,u⟩,step,eq⟩ := Assign.bind_some_iff.mp ok
      cases r with
      | throwValue | typeError => cases eq
      | normal b =>
        cases b <;> cases eq
        exact .assign (set_iff.mpr step)
  · intro ok
    cases ok with
    | define node applied =>
      rw [applyChange]
      exact Assign.bind_some_iff.mpr
        ⟨_,node,Assign.bind_some_iff.mpr ⟨_,define_iff.mpr applied,rfl⟩⟩
    | assign written => rw [applyChange,set_iff.mp written];rfl

def setup (i : ObjectId) (h : Store) : List Item → Option Store
  | [] => some h
  | a :: rest => do
    let (change,u) ← prepare h a.init
    setup i (← applyChange u i (.string a.units) change) rest

inductive Installed (i : ObjectId) : Store → List Item → Store → Prop where
  | finish : Installed i h [] h
  | next : prepare h a.init = some (c,u) → Changed u i (.string a.units) c v →
      Installed i v rest t → Installed i h (a :: rest) t

theorem setup_iff {i h items t} : setup i h items = some t ↔ Installed i h items t := by
  constructor
  · intro ok
    induction items generalizing h with
    | nil => cases ok; exact .finish
    | cons a rest ih =>
      rw [setup] at ok
      obtain ⟨⟨c,u⟩,prepared,ok⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨v,changed,next⟩ := Assign.bind_some_iff.mp ok
      exact .next prepared (change_iff.mp changed) (ih next)
  · intro ok
    induction ok with
    | finish => rfl
    | next prepared changed _ ih =>
      rw [setup]
      exact Assign.bind_some_iff.mpr
        ⟨_,prepared,Assign.bind_some_iff.mpr ⟨_,change_iff.mpr changed,ih⟩⟩

end JsProof.Test262.DescriptorBag
