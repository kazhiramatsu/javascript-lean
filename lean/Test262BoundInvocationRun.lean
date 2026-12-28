import Test262BoundInvocationSteps

/-! Public observations read the returned identity in the final heap.
Expected outer bindings are read in the Script environment, outside
the callee's formal parameters. These scripts do not reassign globals. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundInvocation
open Objects
open DescriptorScripts (Store V boolean)

def observed (h : Store) (v : V) : Readout → Option V
  | .self => some v
  | .owns k => do
    let .object i := v | none
    let obj ← h.node i
    return boolean (obj.own (.string k)).isSome
  | .field k => do
    let .object i := v | none
    read h i (.string k)
  | .unbox => do
    let .object i := v | none
    let some (.flag flag) := h.extra.boxed.lookup i | none
    return boolean flag

def expected (s : Installed) : Atom → Option V
  | .constant v => some (bindingValue v)
  | .binding name => DescriptorScripts.lookup s.heap name
  | _ => none

def holds (s : Installed) (v : V) (h : Store) (q : Observation) : Bool :=
  match observed h v q.read,expected s q.expected with
  | some x,some y => Test262.Properties.same x y
  | _,_ => false

def Witness (s : Installed) (v : V) (h : Store) (q : Observation) : Prop :=
  ∃ x, observed h v q.read = some x ∧ expected s q.expected = some x

theorem holds_iff {s : Installed} {v : V} {h : Store} {q : Observation} :
    holds s v h q = true ↔ Witness s v h q := by
  constructor
  · intro ok
    unfold holds at ok
    cases left : observed h v q.read with
    | none => rw [left] at ok;cases ok
    | some x =>
      cases right : expected s q.expected with
      | none => rw [left,right] at ok;cases ok
      | some y =>
        rw [left,right] at ok
        have same := (Test262.Properties.same_iff x y).mp ok
        cases same
        exact ⟨_,left,right⟩
  · rintro ⟨x,left,right⟩
    rw [holds,left,right]
    exact (Test262.Properties.same_iff x x).mpr rfl

def checkAt (strict : Bool) (p : Program) (s : Installed) :=
  match run strict p s with
  | none => false
  | some (v,h) => p.observations.all (holds s v h)

def Meets (strict : Bool) (p : Program) (s : Installed) :=
  ∃ v h, Ran strict p s v h ∧ ∀ q ∈ p.observations, Witness s v h q

theorem at_iff {strict : Bool} {p : Program} {s : Installed} :
    checkAt strict p s = true ↔ Meets strict p s := by
  constructor
  · intro ok
    unfold checkAt at ok
    cases ran : run strict p s with
    | none => rw [ran] at ok;cases ok
    | some pair =>
      obtain ⟨v,h⟩ := pair
      rw [ran] at ok
      exact ⟨_,_,run_iff.mp ran,fun q mem => holds_iff.mp ((Values.checked_all _ _).mp ok q mem)⟩
  · rintro ⟨v,h,ran,all⟩
    rw [checkAt,run_iff.mpr ran]
    exact (Values.checked_all _ _).mpr fun q mem => holds_iff.mpr (all q mem)

def check (p : Program) : Bool :=
  !p.observations.isEmpty && match bind p with
    | none => false
    | some s => checkAt false p s && checkAt true p s

def Verified (p : Program) : Prop :=
  p.observations.isEmpty = false ∧ ∃ s, bind p = some s ∧
    s.binding.args = p.bound.map bindingValue ∧ ∀ strict, Meets strict p s

theorem check_iff {p : Program} : check p = true ↔ Verified p := by
  rw [check,Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨nonempty,ok⟩
    cases made : bind p with
    | none => rw [made] at ok;cases ok
    | some s =>
      rw [made] at ok
      obtain ⟨sloppy,strict⟩ := Bool.and_eq_true_iff.mp ok
      refine ⟨nonempty,s,made,binding_order made,?_⟩
      intro m
      cases m
      · exact at_iff.mp sloppy
      · exact at_iff.mp strict
  · rintro ⟨nonempty,s,made,_,both⟩
    rw [made]
    exact ⟨nonempty,Bool.and_eq_true_iff.mpr
      ⟨at_iff.mpr (both false),at_iff.mpr (both true)⟩⟩

theorem unique_result {strict : Bool} {p : Program} {s : Installed}
    {v w : V} {h t : Store} (a : Ran strict p s v h) (b : Ran strict p s w t) :
    v = w ∧ h = t :=
  Prod.mk.inj (Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b)))

end JsProof.Test262.BoundInvocation
