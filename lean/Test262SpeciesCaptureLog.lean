import Test262SpeciesCaptureObservation

/-! A second observation binds the values read from arguments to the
actual invocation log. The constructor has one call with one number.
Its fresh this has the declared prototype, and an explicitly returned
array has a different identity even when it has no elements. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SpeciesCaptures
open Objects
open DescriptorScripts (guard_then)

def history (h : Realm) (fn : ObjectId) :=
  (h.extra.calls.filter (fun row => row.1 == fn)).map Prod.snd

def uniqueCall (h : Realm) (fn n : Nat) : Option ObjectId :=
  match history h fn with
  | [(.object self,[arg])] =>
    if Properties.same arg (SpeciesScripts.index n) then some self else none
  | _ => none

variable {h : Realm} {p : Program} {fn n self : Nat}

theorem unique_iff : uniqueCall h fn n = some self ↔
    history h fn = [(.object self,[SpeciesScripts.index n])] := by
  constructor
  · intro seen
    unfold uniqueCall at seen
    split at seen
    · next id arg eq =>
      split at seen
      · next same =>
        cases seen
        rw [eq,(Properties.same_iff _ _).mp same]
      · cases seen
    · cases seen
  · intro log
    rw [uniqueCall,log]
    dsimp only
    exact ite_eq_left ((Properties.same_iff _ _).mpr rfl)

def saved (code : Code) (h : Realm) (self : ObjectId) : Option Bool := do
  let some g := code.globals | return true
  let receiver ← SpeciesScripts.objectNamed h g.receiver
  let existing ← SpeciesScripts.objectNamed h g.existing
  let result ← SpeciesScripts.objectNamed h g.result
  return decide (receiver = self ∧ existing = result ∧ result ≠ self)

def Saved (code : Code) (h : Realm) (self : ObjectId) : Prop :=
  match code.globals with
  | none => True
  | some g =>
    SpeciesScripts.objectNamed h g.receiver = some self ∧
      ∃ actual, SpeciesScripts.objectNamed h g.existing = some actual ∧
        SpeciesScripts.objectNamed h g.result = some actual ∧ actual ≠ self

theorem saved_iff {code : Code} : saved code h self = some true ↔ Saved code h self := by
  unfold saved Saved
  cases code.globals with
  | none => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | some g =>
    constructor
    · intro ok
      obtain ⟨id,receiver,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨i,existing,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨j,result,eq⟩ := Assign.bind_some_iff.mp rest
      have yes : id = self ∧ i = j ∧ j ≠ self := of_decide_eq_true (Option.some.inj eq)
      exact ⟨receiver.trans (congrArg some yes.1),j,existing.trans (congrArg some yes.2.1),
        result,yes.2.2⟩
    · rintro ⟨receiver,j,existing,result,ne⟩
      refine Assign.bind_some_iff.mpr ⟨_,receiver,Assign.bind_some_iff.mpr ⟨_,existing,?_⟩⟩
      refine Assign.bind_some_iff.mpr ⟨_,result,congrArg some ?_⟩
      apply decide_eq_true
      exact ⟨rfl,rfl,ne⟩

def inspectCall (p : Program) (h : Realm) (n : Nat) : Option ObjectId := do
  let id ← SpeciesScripts.objectNamed h p.fn
  guard (SpeciesScripts.kind h id).constructible
  let self ← uniqueCall h id n
  let proto ← SpeciesProperties.objectPrototype h id
  let recv ← h.node self
  guard (decide (recv.prototype = some proto))
  guard (← saved p.code h self)
  return self

def Recorded (p : Program) (h : Realm) (n self : Nat) : Prop :=
  ∃ id proto o, SpeciesScripts.objectNamed h p.fn = some id ∧ SpeciesEdits.HasConstruct h id ∧
    history h id = [(.object self,[SpeciesScripts.index n])] ∧
    SpeciesProperties.objectPrototype h id = some proto ∧ h.node self = some o ∧
    o.prototype = some proto ∧ Saved p.code h self

theorem recorded_iff : inspectCall p h n = some self ↔ Recorded p h n self := by
  constructor
  · intro ok
    obtain ⟨id,fn,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨slot,rest⟩ := guard_then.mp rest
    obtain ⟨i,seen,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨proto,found,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨same,rest⟩ := guard_then.mp rest
    obtain ⟨b,kept,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨yes,eq⟩ := guard_then.mp rest
    rw [yes] at kept
    cases eq
    exact ⟨_,_,_,fn,SpeciesEdits.slot_iff.mp slot,unique_iff.mp seen,found,node,
      of_decide_eq_true same,saved_iff.mp kept⟩
  · rintro ⟨id,proto,o,fn,slot,seen,found,node,same,kept⟩
    refine Assign.bind_some_iff.mpr ⟨_,fn,guard_then.mpr ⟨SpeciesEdits.slot_iff.mpr slot,?_⟩⟩
    refine Assign.bind_some_iff.mpr ⟨_,unique_iff.mpr seen,Assign.bind_some_iff.mpr ⟨_,found,?_⟩⟩
    refine Assign.bind_some_iff.mpr ⟨_,node,guard_then.mpr ⟨decide_eq_true same,?_⟩⟩
    exact Assign.bind_some_iff.mpr ⟨_,saved_iff.mpr kept,rfl⟩

end JsProof.Test262.SpeciesCaptures
