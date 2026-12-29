import ObjectOwnDescriptors
import ObjectDefineOwn
import ObjectProxyAssign

/-! The effectful Object.getOwnPropertyDescriptors protocol for object
inputs. Take one key snapshot before creating the descriptor map. Each
own-descriptor query sees the complete state of the preceding step.
Absent descriptors are omitted. A failed internal query stops the
iteration with its exact post-state. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.OwnDescriptors.Effects
variable {S : Type}

abbrev Bags := Descriptor → Object
abbrev Result (S : Type) := Outcome S ObjectId

def insert (bag : Bags) (h : Heap S) (dest : ObjectId) (k : Key) (d : Descriptor) :
    Option (Heap S) := do
  let (i,t) := h.allocate (bag d)
  let o ← t.node dest
  let after ← Properties.define o k (.full (.fresh (.object i)))
  return t.setNode dest after

def Inserts (bag : Bags) (h : Heap S) (dest : ObjectId) (k : Key) (d : Descriptor)
    (u : Heap S) : Prop :=
  ∃ i t o after, h.allocate (bag d) = (i,t) ∧ t.node dest = some o ∧
    Properties.Applied o k (.full (.fresh (.object i))) after ∧ t.setNode dest after = u

theorem inserts_iff {bag : Bags} {h t : Heap S} {dest k d} :
    insert bag h dest k d = some t ↔ Inserts bag h dest k d t := by
  unfold insert
  constructor
  · intro ok
    obtain ⟨o,own,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨after,defined,ok⟩ := Assign.bind_some_iff.mp ok
    exact ⟨_,_,o,after,rfl,own,Properties.define_iff.mp defined,Option.some.inj ok⟩
  · rintro ⟨i,u,o,after,alloc,own,defined,rfl⟩
    cases alloc
    exact Assign.bind_some_iff.mpr ⟨o,own,Assign.bind_some_iff.mpr
      ⟨after,Properties.define_iff.mpr defined,rfl⟩⟩

def visit (ops : Assign.Ops S) (bag : Bags) (src dest : ObjectId) :
    Heap S → List Key → Option (Result S)
  | h,[] => some (.normal dest,h)
  | h,k::ks => do
    let report ← ops.own h src k
    report.bind fun d t =>
      match d with
      | none => visit ops bag src dest t ks
      | some value => do visit ops bag src dest (← insert bag t dest k value) ks

inductive Steps (ops : Assign.Ops S) (bag : Bags) (src dest : ObjectId) :
    Heap S → List Key → Result S → Prop where
  | done : Steps ops bag src dest h [] (.normal dest,h)
  | skip : ops.own h src k = some (.normal none,t) → Steps ops bag src dest t ks out →
      Steps ops bag src dest h (k::ks) out
  | present : ops.own h src k = some (.normal (some d),t) → Inserts bag t dest k d u →
      Steps ops bag src dest u ks out → Steps ops bag src dest h (k::ks) out
  | failed : ops.own h src k = some (.typeError,t) →
      Steps ops bag src dest h (k::ks) (.typeError,t)
  | raised : ops.own h src k = some (.throwValue v,t) →
      Steps ops bag src dest h (k::ks) (.throwValue v,t)

variable {ops : Assign.Ops S} {bag : Bags} {src dest : ObjectId} {ks : List Key}
  {h : Heap S} {out : Result S}

theorem visit_iff : visit ops bag src dest h ks = some out ↔ Steps ops bag src dest h ks out := by
  constructor
  · intro ok
    induction ks generalizing h with
    | nil => cases ok; exact .done
    | cons k ks ih =>
      rw [visit] at ok
      obtain ⟨⟨result,t⟩,seen,next⟩ := Assign.bind_some_iff.mp ok
      cases result with
      | typeError => cases next; exact .failed seen
      | throwValue => cases next; exact .raised seen
      | normal d =>
        cases d with
        | none => exact .skip seen (ih next)
        | some value =>
          obtain ⟨u,added,more⟩ := Assign.bind_some_iff.mp next
          exact .present seen (inserts_iff.mp added) (ih more)
  · intro proof
    induction proof with
    | done => rfl
    | failed seen | raised seen => rw [visit,seen]; rfl
    | skip seen _ ih => rw [visit,seen]; exact ih
    | present seen added _ ih =>
      rw [visit,seen]
      exact Assign.bind_some_iff.mpr ⟨_,rfl,Assign.bind_some_iff.mpr ⟨_,inserts_iff.mpr added,ih⟩⟩

def run (ops : Assign.Ops S) (bag : Bags) (proto : ObjectId) (h : Heap S) (src : ObjectId) :
    Option (Result S) := do
  let snapshot ← ops.keys h src
  snapshot.bind fun ks t =>
    let (dest,u) := t.allocate (blank proto)
    visit ops bag src dest u ks

inductive Mapped (ops : Assign.Ops S) (bag : Bags) (proto : ObjectId) (h : Heap S)
    (src : ObjectId) : Result S → Prop where
  | ready : ops.keys h src = some (.normal names,t) → t.allocate (blank proto) = (slot,u) →
      Steps ops bag src slot u names result → Mapped ops bag proto h src result
  | failed : ops.keys h src = some (.typeError,t) → Mapped ops bag proto h src (.typeError,t)
  | raised : ops.keys h src = some (.throwValue v,t) → Mapped ops bag proto h src (.throwValue v,t)

theorem run_iff {proto} : run ops bag proto h src = some out ↔ Mapped ops bag proto h src out := by
  unfold run
  constructor
  · intro ok
    obtain ⟨⟨result,t⟩,seen,next⟩ := Assign.bind_some_iff.mp ok
    cases result with
    | typeError => cases next; exact .failed seen
    | throwValue => cases next; exact .raised seen
    | normal => exact .ready seen rfl (visit_iff.mp next)
  · intro done
    cases done with
    | failed seen | raised seen => rw [seen]; rfl
    | ready seen alloc fills =>
      cases alloc
      rw [seen]
      exact visit_iff.mpr fills

theorem Mapped.deterministic {proto} {other : Result S}
    (a : Mapped ops bag proto h src out) (b : Mapped ops bag proto h src other) : out = other :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

end JsProof.Objects.OwnDescriptors.Effects
