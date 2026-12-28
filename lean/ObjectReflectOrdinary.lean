import ObjectReflectTrap
import ObjectIntegrityOrdinary
import ObjectLineage
import ObjectDelete
import ObjectAssignPlan

/-! Ordinary internal methods for Reflect. In particular false from
[[Set]], [[Delete]] or [[DefineOwnProperty]] stays an ordinary Boolean
completion, independent of the script's strictness. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Reflection
variable {S : Type}

def boolResult (step : Option (Outcome S Bool)) := step.map (Outcome.map Trap.flag)

def describe (root : ObjectId) (h : Heap S) : Option Descriptor → Outcome S Value
  | none => (.normal .undef,h)
  | some d =>
    let (i,t) := h.allocate (Trap.descriptor root (.full d))
    (.normal (.object i),t)

def ordinary (root : ObjectId) (call : Calls S) (h : Heap S) (i : ObjectId) :
    Action → Option (Outcome S Value)
  | .define k d => boolResult (Integrity.ordinary.define h i k d)
  | .erase k => boolResult (Deletion.remove h i k)
  | .read k r => get call h i k r h.nodes.length
  | .own k => do return describe root h ((← h.node i).own k)
  | .prototype => Lineage.direct h i
  | .has k => do return (.normal (Trap.flag (← search h i k h.nodes.length).isSome),h)
  | .extensible => boolResult (Integrity.ordinary.extensible h i)
  | .prevent => boolResult (Integrity.ordinary.prevent h i)
  | .write k v r => boolResult (set call h i k v r h.nodes.length)

def Defined (h : Heap S) (i : ObjectId) (k : Key) (d : Properties.Fields)
    (out : Outcome S Value) : Prop :=
  ∃ o, h.node i = some o ∧
    ((∃ u, Properties.Applied o k d u ∧ out = (.normal (Trap.flag true),h.setNode i u)) ∨
    (¬(∃ u, Properties.Applied o k d u)) ∧ out = (.normal (Trap.flag false),h))

def Performed (root : ObjectId) (call : Calls S) (h : Heap S) (i : ObjectId)
    (a : Action) (out : Outcome S Value) : Prop :=
  match a with
  | .define k d => Defined h i k d out
  | .erase k => ∃ b, Deletion.Removed h i k b ∧ out = b.map Trap.flag
  | .read k r => Get call h i k r h.nodes.length out
  | .own k => ∃ o, h.node i = some o ∧ out = describe root h (o.own k)
  | .prototype => ∃ o, h.node i = some o ∧ out = (.normal (Prototypes.encode o.prototype),h)
  | .has k => ∃ hit, Search h i k h.nodes.length hit ∧ out = (.normal (Trap.flag hit.isSome),h)
  | .extensible => ∃ o, h.node i = some o ∧ out = (.normal (Trap.flag o.extensible),h)
  | .prevent => ∃ o, h.node i = some o ∧
      out = (.normal (Trap.flag true),h.setNode i (Integrity.close o))
  | .write k v r => ∃ b, Set call h i k v r h.nodes.length b ∧ out = b.map Trap.flag

variable {root i : ObjectId} {h : Heap S} {k : Key} {d : Properties.Fields}
  {call : Calls S} {out : Outcome S Value} {a : Action}

theorem defined_iff :
    ordinary root call h i (.define k d) = some out ↔ Defined h i k d out := by
  unfold Defined
  cases found : h.node i with
  | none =>
    constructor
    · intro ok
      simp only [ordinary,Integrity.ordinary,found] at ok
      cases ok
    · rintro ⟨_,no,_⟩;cases no
  | some o =>
    cases result : Properties.define o k d with
    | some u =>
      have yes : ordinary root call h i (.define k d) =
          some (.normal (Trap.flag true),h.setNode i u) := by
        simp only [ordinary,Integrity.ordinary,found,Bind.bind,Option.bind,result]
        rfl
      constructor
      · intro ok
        exact ⟨o,rfl,.inl ⟨u,Properties.define_iff.mp result,(Option.some.inj (yes.symm.trans ok)).symm⟩⟩
      · rintro ⟨_,eq,allowed⟩
        cases eq
        rcases allowed with ⟨t,other,rfl⟩ | ⟨impossible,_⟩
        · rw [(Properties.define_iff.mp result).unique other] at yes
          exact yes
        · exact False.elim (impossible ⟨u,Properties.define_iff.mp result⟩)
    | none =>
      have no : ordinary root call h i (.define k d) =
          some (.normal (Trap.flag false),h) := by
        simp only [ordinary,Integrity.ordinary,found,Bind.bind,Option.bind,result]
        rfl
      constructor
      · intro ok
        exact ⟨o,rfl,.inr ⟨Properties.rejected_iff.mp result,(Option.some.inj (no.symm.trans ok)).symm⟩⟩
      · rintro ⟨_,eq,allowed⟩
        cases eq
        rcases allowed with ⟨t,other,_⟩ | ⟨_,rfl⟩
        · exact False.elim (Properties.rejected_iff.mp result ⟨t,other⟩)
        · exact no

private theorem mapped {α β : Type} {value : Option α} {test : α → Prop}
    (hit : ∀ x, value = some x ↔ test x) (f : α → β) (result : β) :
    value.map f = some result ↔ ∃ x, test x ∧ result = f x := by
  constructor
  · intro eq
    cases found : value with
    | none => rw [found] at eq;cases eq
    | some x =>
      rw [found] at eq
      exact ⟨x,(hit x).mp found,(Option.some.inj eq).symm⟩
  · rintro ⟨x,proof,rfl⟩
    rw [(hit x).mpr proof]
    rfl

theorem performed_iff :
    ordinary root call h i a = some out ↔ Performed root call h i a out := by
  cases a with
  | define => exact defined_iff
  | erase =>
    exact mapped (fun _ => Deletion.remove_iff) (Outcome.map Trap.flag) out
  | read => exact Objects.get_iff.symm
  | own k =>
    unfold ordinary Performed
    constructor
    · intro eq
      obtain ⟨o,found,hit⟩ := Assign.bind_some_iff.mp eq
      exact ⟨o,found,(Option.some.inj hit).symm⟩
    · rintro ⟨o,found,rfl⟩
      exact Assign.bind_some_iff.mpr ⟨o,found,rfl⟩
  | prototype => exact Lineage.direct_iff
  | has k =>
    unfold ordinary Performed
    constructor
    · intro eq
      obtain ⟨hit,found,done⟩ := Assign.bind_some_iff.mp eq
      exact ⟨hit,search_iff.mpr found,(Option.some.inj done).symm⟩
    · rintro ⟨hit,found,rfl⟩
      exact Assign.bind_some_iff.mpr ⟨hit,search_iff.mp found,rfl⟩
  | extensible | prevent =>
    unfold ordinary Performed
    cases found : h.node i with
    | none =>
      constructor
      · intro eq
        simp only [Integrity.ordinary,found] at eq
        cases eq
      · rintro ⟨_,no,_⟩;cases no
    | some o =>
      constructor
      · intro eq
        simp only [Integrity.ordinary,found] at eq
        exact ⟨o,rfl,(Option.some.inj eq).symm⟩
      · rintro ⟨_,eq,rfl⟩
        cases eq
        simp only [Integrity.ordinary,found]
        rfl
  | write =>
    exact mapped (fun _ => Objects.set_iff.symm) (Outcome.map Trap.flag) out

end JsProof.Objects.Reflection
