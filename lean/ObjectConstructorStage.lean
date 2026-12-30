import ObjectErrorRealm

/-! Execution contexts control the realm of a newly created exception.
Resuming a owner propagates the already created exception unchanged.
No second rejection or ordinary entry can follow an outstanding throw. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.ConstructorStage
open ErrorRealm

structure State where
  current : Origin
  suspended : List Origin := []
  thrown : Option Fault := none

inductive Event where
  | push (into : Origin)
  | pop
  | reject (why : Tag)

def step (s : State) : Event → Option State
  | .push r =>
    if s.thrown.isSome then none else some ⟨r,s.current::s.suspended,none⟩
  | .pop =>
    match s.suspended with
    | [] => none
    | r::tail => some ⟨r,tail,s.thrown⟩
  | .reject e =>
    if s.thrown.isSome then none else some {s with thrown := some ⟨s.current,e⟩}

inductive Step : State → Event → State → Prop where
  | push : Step ⟨a,xs,none⟩ (.push b) ⟨b,a::xs,none⟩
  | pop : Step ⟨a,b::xs,e⟩ .pop ⟨b,xs,e⟩
  | reject : Step ⟨a,xs,none⟩ (.reject k) ⟨a,xs,some ⟨a,k⟩⟩

def run (s : State) : List Event → Option State
  | [] => some s
  | e::es => (step s e).bind fun t => run t es

inductive Trace : State → List Event → State → Prop where
  | nil : Trace s [] s
  | cons : Step s e t → Trace t es u → Trace s (e::es) u

theorem step_iff : step s e = some t ↔ Step s e t := by
  constructor
  · obtain ⟨a,xs,h⟩ := s
    cases e with
    | pop =>
      cases xs <;> simp only [step] <;> intro eq <;> cases eq
      exact .pop
    | push =>
      cases h <;> intro eq <;> cases eq
      exact .push
    | reject =>
      cases h <;> intro eq <;> cases eq
      exact .reject
  · intro h
    cases h <;> rfl

theorem run_iff : run s es = some t ↔ Trace s es t := by
  constructor
  · induction es generalizing s with
    | nil => intro eq;cases eq;exact .nil
    | cons e es ih =>
      rw [run]
      cases h : step s e with
      | none => intro eq;cases eq
      | some next => exact fun rest => .cons (step_iff.mp h) (ih rest)
  · intro h
    induction h with
    | nil => rfl
    | cons first _ ih => rw [run,step_iff.mpr first]; exact ih

def Returned (owner : Origin) (es : List Event) (out : Fault) : Prop :=
  Trace ⟨owner,[],none⟩ es ⟨owner,[],some out⟩

theorem determined (one : Returned owner es x) (two : Returned owner es y) : x = y := by
  have eq := (run_iff.mpr one).symm.trans (run_iff.mpr two)
  cases eq
  rfl

theorem before_pop (a b : Origin) (k : Tag) :
    Returned a [.push b,.reject k,.pop] ⟨b,k⟩ := run_iff.mp rfl

theorem after_pop (a b : Origin) (k : Tag) :
    Returned a [.push b,.pop,.reject k] ⟨a,k⟩ := run_iff.mp rfl

theorem propagated (s t : State) (ok : Trace s es t) (pending : s.thrown = some e) :
    t.thrown = some e := by
  induction ok with
  | nil => exact pending
  | cons first _ ih =>
    apply ih
    cases first with
    | push | reject => cases pending
    | pop => exact pending

end JsProof.Objects.ConstructorStage
