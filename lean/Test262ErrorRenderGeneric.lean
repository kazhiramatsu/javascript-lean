import Test262ErrorRenderInstance

/-!
The generic call form materializes a new ordinary object for each assertion. Missing properties and inherited defaults are distinguished. The entire assertion sequence advances a shared heap in source order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorRender
open JsProof.Values JsProof.Objects
open Objects.ErrorText (nameKey messageKey defaultName join)
open Objects.Conversion (toStringKey)
open GlobalVisibility (ascii varKey)

def insert (o : Object) (key : Key) : Option Text → Object
  | none => o
  | some s => o.put key (.fresh (text s))

def literal (x : Input) :=
  insert (insert {prototype := some 0} nameKey x.name) messageKey x.message

theorem literal_name (x : Input) :
    (literal x).own nameKey = x.name.map (fun s => .fresh (text s)) := by
  rcases x with ⟨n,m⟩
  cases n <;> cases m <;> rfl

theorem literal_message (x : Input) :
    (literal x).own messageKey = x.message.map (fun s => .fresh (text s)) := by
  rcases x with ⟨n,m⟩
  cases n <;> cases m <;> rfl

theorem literal_proto (x : Input) : (literal x).prototype = some 0 := by
  rcases x with ⟨n,m⟩
  cases n <;> cases m <;> rfl

structure Prototypes (h : Store) : Prop where
  object : h.node 0 = some objectPrototype
  error : h.node 1 = some errorPrototype

theorem Prototypes.preserve (ok : Prototypes h) (o : Object) : Prototypes (h.allocate o).2 :=
  ⟨Heap.allocate_preserves ok.object _,Heap.allocate_preserves ok.error _⟩

theorem field {h : Store} {i : ObjectId} {x : Input} {k : Key} {s : Option Text}
    (ok : Prototypes h) (node : h.node i = some (literal x))
    (entry : (literal x).own k = s.map (fun a => .fresh (text a)))
    (absent : objectPrototype.own k = none)
    (valid : Strings.allowed (s.getD fallback) = true)
    (op : Strings.Ops (List ObjectId)) (call : Calls (List ObjectId)) :
    ErrorText.ReadField op call h i k fallback (.normal (s.getD fallback),h) := by
  have enough : 2 ≤ h.nodes.length := Heap.node_lt ok.error
  cases s with
  | none =>
    have miss : Get call h i k (.object i) 2 (.normal .undef,h) :=
      ⟨none,.parent node entry (literal_proto x) (.missing ok.object absent rfl),.absent⟩
    exact .defaultValue (miss.mono enough)
  | some v =>
    have hit : Get call h i k (.object i) 1 (.normal (text v),h) := ⟨_,.own node entry,.data⟩
    exact text_field (hit.mono (Nat.le_trans (by decide : 1 ≤ 2) enough)) valid

structure Assertion where
  input : Input
  expect : Text
  deriving Lean.ToExpr

def Assertion.ok (a : Assertion) : Bool := a.input.valid && decide (a.input.answer = a.expect)

def Checked (h : Store) (a : Assertion) (t : Store) : Prop :=
  let i := h.nodes.length
  h.allocate (literal a.input) = (i,t) ∧ h.node i = none ∧
  t.node i = some (literal a.input) ∧ Prototypes t ∧
  ∀ (op : Strings.Ops (List ObjectId)) (call : Calls (List ObjectId)),
    Get call h 1 toStringKey (.object 1) 1 (.normal (.object 2),h) ∧
    ErrorText.invoke op call t (.object i) = some (.normal (text a.expect),t)

theorem checked (ok : Prototypes h) {a : Assertion} (yes : a.ok = true) :
    Checked h a (h.allocate (literal a.input)).2 := by
  rw [Assertion.ok,Bool.and_eq_true,decide_eq_true_eq] at yes
  have fields := yes.1
  rw [Input.valid,well,Bool.and_eq_true,Bool.and_eq_true] at fields
  have parent := ok.preserve (literal a.input)
  have node := h.node_allocate (literal a.input)
  refine ⟨rfl,h.allocate_fresh (literal a.input),node,parent,?_⟩
  intro op call
  have owned : errorPrototype.own toStringKey = some (.data (.object 2) true false true) := rfl
  refine ⟨⟨_,.own ok.error owned,.data⟩,?_⟩
  rw [← yes.2]
  exact joined ⟨field parent node (literal_name a.input) rfl fields.1.1 _ _,
    field parent node (literal_message a.input) rfl fields.1.2 _ _⟩ fields.2

inductive Sequence : Store → List Assertion → Store → Prop where
  | empty : Sequence h [] h
  | more : Checked h a t → Sequence t xs u → Sequence h (a::xs) u

def all : List Assertion → Bool
  | [] => true
  | a::xs => a.ok && all xs

theorem visited (yes : all xs = true) (ok : Prototypes h) : ∃ t, Sequence h xs t := by
  induction xs generalizing h with
  | nil => exact ⟨_,.empty⟩
  | cons a xs ih =>
    rw [all,Bool.and_eq_true] at yes
    have c := checked ok yes.1
    obtain ⟨t,steps⟩ := ih yes.2 c.2.2.2.1
    exact ⟨_,.more c steps⟩

theorem Sequence.growth (run : Sequence h xs t) :
    t.nodes.length = h.nodes.length + xs.length := by
  induction run with
  | empty => rfl
  | @more h a t xs u first tail ih =>
    have eq : t = (h.allocate (literal a.input)).2 := (congrArg Prod.snd first.1).symm
    rw [ih,eq,Heap.allocate]
    dsimp only
    rw [List.length_append,List.length_cons,List.length_nil,List.length_cons,Nat.add_right_comm]
    rfl

end JsProof.Test262.ErrorRender
