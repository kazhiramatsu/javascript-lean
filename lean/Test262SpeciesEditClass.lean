import Test262Species

/-! ArraySpeciesCreate tests for a construct internal method before
entering a function body. A constructor may itself throw. Failure to
model its execution must not be converted into an IsConstructor failure.
ProxyCreate preserves the construct method independently of revocation.
An empty handler forwards a permitted construction to its target. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SpeciesEdits
open Objects

def OrdinaryConstructor (h : SpeciesScripts.Realm) (id : ObjectId) : Prop :=
  ∃ code, SpeciesScripts.entry id h.extra.functions = some code ∧ code ≠ .species

def ConstructorSlot (h : SpeciesScripts.Realm) (id : ObjectId) : Prop :=
  id = ArrayScripts.arrayCtor ∨ h.extra.foreign.any (fun pair => pair.1 == id) = true ∨
    h.extra.foreign.any (fun pair => pair.2 == id) = true ∨ OrdinaryConstructor h id

variable {h t : SpeciesScripts.Realm} {id size : Nat} {out : Outcome SpeciesScripts.State ObjectId}

theorem direct_slot_iff : (SpeciesScripts.directKind h id).constructible = true ↔ ConstructorSlot h id := by
  unfold SpeciesScripts.directKind ConstructorSlot
  split
  · next current => exact ⟨fun _ => .inl current,fun _ => rfl⟩
  · next localId =>
    split
    · next array => exact ⟨fun _ => .inr (.inl array),fun _ => rfl⟩
    · next foreignArray =>
      split
      · next obj => exact ⟨fun _ => .inr (.inr (.inl obj)),fun _ => rfl⟩
      · next foreignObject =>
        have remaining : (id = ArrayScripts.arrayCtor ∨
            h.extra.foreign.any (fun pair => pair.1 == id) = true ∨
            h.extra.foreign.any (fun pair => pair.2 == id) = true ∨ OrdinaryConstructor h id) ↔
            OrdinaryConstructor h id := by
          constructor
          · intro anySlot
            exact ((anySlot.resolve_left localId).resolve_left foreignArray).resolve_left foreignObject
          · exact fun ok => .inr (.inr (.inr ok))
        rw [remaining,OrdinaryConstructor]
        cases SpeciesScripts.entry id h.extra.functions with
        | none => exact ⟨(fun eq => by cases eq),by rintro ⟨_,eq,_⟩;cases eq⟩
        | some code =>
          cases code with
          | species => exact ⟨(fun eq => by cases eq),by rintro ⟨_,eq,no⟩;cases eq;exact False.elim (no rfl)⟩
          | _ => exact ⟨fun _ => ⟨_,rfl,by intro eq;cases eq⟩,fun _ => rfl⟩

theorem ordinary_body (ok : SpeciesScripts.userConstruct h id size = some out) :
    OrdinaryConstructor h id := by
  obtain ⟨code,known,rest⟩ := Assign.bind_some_iff.mp ok
  refine ⟨code,known,?_⟩
  intro eq
  cases eq
  obtain ⟨fn,_,body⟩ := Assign.bind_some_iff.mp rest
  cases property : fn.own SpeciesScripts.prototypeKey with
  | none => rw [property] at body;cases body
  | some descriptor =>
    rw [property] at body
    cases descriptor with
    | accessor => cases body
    | data v => cases v <;> cases body

theorem construct_slot (ok : SpeciesScripts.directConstruct h id size = some out) :
    ConstructorSlot h id := by
  unfold SpeciesScripts.directConstruct at ok
  split at ok
  · next same => exact .inl same
  · exact .inr (.inr (.inr (ordinary_body ok)))

theorem constructible (ok : SpeciesScripts.directConstruct h id size = some out) :
    (SpeciesScripts.directKind h id).constructible = true :=
  direct_slot_iff.mpr (construct_slot ok)

theorem ordinary_constructor (ordinary : OrdinaryConstructor h id) :
    (SpeciesScripts.directKind h id).constructible = Constructors.isConstructor .ordinary ∧
      Constructors.Constructible .ordinary :=
  ⟨direct_slot_iff.mpr (.inr (.inr (.inr ordinary))),.ordinary⟩

def HasConstruct (h : SpeciesScripts.Realm) (id : ObjectId) : Prop :=
  match SpeciesScripts.entry id h.extra.methods with
  | some flags => flags.construct = true
  | none => ConstructorSlot h id

theorem slot_iff : (SpeciesScripts.kind h id).constructible = true ↔ HasConstruct h id := by
  rw [HasConstruct,SpeciesScripts.kind]
  cases SpeciesScripts.entry id h.extra.methods with
  | none => exact direct_slot_iff
  | some flags =>
    dsimp only
    cases flags.construct <;> exact Iff.rfl

theorem dispatch (slot : HasConstruct h id) (n : Nat) :
    ArraySpecies.finish SpeciesScripts.species h n (.object id) = SpeciesScripts.construct h id n := by
  unfold ArraySpecies.finish
  exact ite_eq_left (slot_iff.mpr slot)

theorem unresolved_constructor (slot : HasConstruct h id)
    (absent : SpeciesScripts.construct h id size = none) :
    ArraySpecies.finish SpeciesScripts.species h size (.object id) = none :=
  (dispatch slot size).trans absent

theorem missing_slot (missing : ¬ HasConstruct h id) (n : Nat) :
    ArraySpecies.finish SpeciesScripts.species h n (.object id) = some (.typeError,h) :=
  ite_eq_right (fun yes => missing (slot_iff.mp yes))

theorem proxy_has_construct (h : SpeciesScripts.Realm) (id : Nat) :
    HasConstruct (SpeciesScripts.proxy h id).2 (SpeciesScripts.proxy h id).1 ↔ HasConstruct h id := by
  rw [← slot_iff,SpeciesScripts.proxy_constructor,slot_iff]

theorem proxy_dispatch (slot : HasConstruct h id) {base : Nat}
    (live : SpeciesScripts.resolve h id = some (some base)) (n : Nat) :
    ArraySpecies.finish SpeciesScripts.species h n (.object id) =
      SpeciesScripts.directConstruct h base n :=
  (dispatch slot n).trans (SpeciesScripts.forwarded_construct live _)

theorem proxy_abort (slot : HasConstruct h id)
    (off : SpeciesScripts.resolve h id = some none) (n : Nat) :
    ArraySpecies.finish SpeciesScripts.species h n (.object id) = some (.typeError,h) :=
  (dispatch slot n).trans (SpeciesScripts.revoked_methods off n .undef []).1

theorem ordinary_allocated (h : SpeciesScripts.Realm) (arity : Nat)
    {code : SpeciesScripts.Body} (ordinary : code ≠ .species) :
    let pair := SpeciesScripts.allocateFunction h arity code
    OrdinaryConstructor pair.2 pair.1 :=
  ⟨code,SpeciesScripts.entry_hit _ _ _,ordinary⟩

theorem constructed {base : Nat} (slot : HasConstruct h id)
    (live : SpeciesScripts.resolve h id = some (some base))
    (made : ArraySpecies.finish SpeciesScripts.species h size (.object id) = some out) :
    ConstructorSlot h base :=
  construct_slot ((proxy_dispatch slot live size).symm.trans made)

end JsProof.Test262.SpeciesEdits
