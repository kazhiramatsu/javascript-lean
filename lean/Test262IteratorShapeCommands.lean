import Test262IteratorShapeResult

/-!
A successful run preserves the declaration bindings between
assertions and threads all allocations, even through a caught error.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorShape
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method staticRead hidden iterProto iterCtor)
open IteratorTrace (Cell Memory Response data root)
open IteratorStream (Env)

def update (s : State) (t : Option Memory) := t.map (fun h => {s with heap := h})

def Updated (s z : State) (R : Memory → Prop) :=
  ∃ h, R h ∧ z = {s with heap := h}

theorem update_iff {s z t R} (rule : ∀ {h}, t = some h ↔ R h) :
    update s t = some z ↔ Updated s z R := by
  constructor
  · intro ok
    obtain ⟨h,got,rfl⟩ := Assign.map_some ok
    exact ⟨h,rule.mp got,rfl⟩
  · rintro ⟨h,hit,rfl⟩
    rw [update,rule.mpr hit];rfl

def base (s : State) (calledNew : Bool) : Option State := do
  let (.typeError,h) ← construct s.heap (if calledNew then some iterCtor else none) | none
  return {s with heap := h}

theorem base_iff {s z b} : base s b = some z ↔ z = s ∧
    construct s.heap (if b then some iterCtor else none) = some (.typeError,s.heap) := by
  cases b <;> constructor
  all_goals first
    | intro h; cases h; exact ⟨rfl,rfl⟩
    | rintro ⟨rfl,_⟩;rfl

def declareClass (s : State) : Option State := do
  guard s.cls.isNone
  let (id,h) ← derive s.heap
  return {s with cls := some id,heap := h}

theorem declared_iff {s z} : declareClass s = some z ↔
    s.cls.isNone = true ∧ ∃ id h, Derived s.heap id h ∧ z = {s with cls := some id,heap := h} := by
  constructor
  · intro ok
    obtain ⟨_,empty,rest⟩ := unpack ok
    obtain ⟨⟨id,h⟩,made,eq⟩ := unpack rest
    cases eq
    exact ⟨guarded empty,id,h,derived_iff.mp made,rfl⟩
  · rintro ⟨empty,id,h,made,rfl⟩
    have ok : (guard s.cls.isNone : Option Unit) = some () := by rw [empty];rfl
    exact repack ok (repack (derived_iff.mpr made) rfl)

def probe (s : State) (e : Entry) : Option State := do
  let _ ← prototype s.heap e
  return s

theorem probe_iff {s e z} : probe s e = some z ↔ Prototype s.heap e ∧ z = s := by
  constructor
  · intro ok
    obtain ⟨⟨⟩,tested,eq⟩ := unpack ok
    cases eq
    exact ⟨prototype_iff.mp tested,rfl⟩
  · rintro ⟨tested,rfl⟩
    exact repack (prototype_iff.mpr tested) rfl

def run (s : State) : Command → Option State
  | .defineGenerator b => declareGenerator s b
  | .declareClass => declareClass s
  | .attempt b => base s b
  | .rejectMember b e a => update s (attempt s b e a)
  | .prototype e => probe s e
  | .subclass own exp => do
    let id ← s.cls
    update s (instanceOf s.heap id own exp)
  | .result m a => update s (result s.heap m a)

def Step (s z : State) : Command → Prop
  | .defineGenerator b => declareGenerator s b = some z
  | .declareClass => s.cls.isNone = true ∧
      ∃ id h, Derived s.heap id h ∧ z = {s with cls := some id,heap := h}
  | .attempt b => z = s ∧ construct s.heap (if b then some iterCtor else none) =
      some (.typeError,s.heap)
  | .rejectMember b e a => Updated s z (Attempt s b e a)
  | .prototype e => Prototype s.heap e ∧ z = s
  | .subclass own exp => ∃ id, s.cls = some id ∧ Updated s z (InstanceOf s.heap id own exp)
  | .result m a => Updated s z (ResultIsIterator s.heap m a)

theorem step_iff {s z cmd} : run s cmd = some z ↔ Step s z cmd := by
  cases cmd with
  | defineGenerator => rfl
  | declareClass => exact declared_iff
  | attempt => exact base_iff
  | rejectMember => exact update_iff attempt_iff
  | prototype => exact probe_iff
  | result => exact update_iff result_iff
  | subclass =>
    constructor
    · intro ok
      obtain ⟨id,cls,ok⟩ := unpack ok
      exact ⟨id,cls,(update_iff instance_iff).mp ok⟩
    · rintro ⟨id,cls,ok⟩
      exact repack cls ((update_iff instance_iff).mpr ok)
end JsProof.Test262.IteratorShape
