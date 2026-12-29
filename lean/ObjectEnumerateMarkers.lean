import ObjectRules

/-!
A separate fresh marker object. The projected Object.prototype has
only the one inherited setter whose effect on this write differs from
ordinary creation. Assignment of a Boolean to __proto__ returns without
changing the prototype. Other keys are own writable data after Set.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Markers
open Values

def legacy : Text := (bytes "__proto__").map Char.toNat
def yes : Value := .primitive (.flag true)
def blank : Object := {prototype := some 1}
def proto := ({} : Object).put (.string legacy) (.accessor (some 2) (some 3) false true)
def world (o : Object) : Heap Unit := ⟨[o,proto,{},{}],()⟩

def call : Calls Unit
  | 3,.object 0,[.primitive (.flag true)],h => (.normal .undef,h)
  | _,_,_,h => (.typeError,h)

def Good (o : Object) : Prop :=
  o.prototype = some 1 ∧ o.extensible = true ∧ o.own (.string legacy) = none ∧
  ∀ k d, o.own (.string k) = some d → d = .fresh yes

def add (o : Object) (k : Text) :=
  if k = legacy then o else o.put (.string k) (.fresh yes)

theorem initial : Good blank := ⟨rfl,rfl,rfl,by intro k d seen; cases seen⟩

variable {o : Object} {k q : Text}

theorem Good.maintained (ok : Good o) (k : Text) : Good (Markers.add o k) := by
  obtain ⟨parent,extensible,empty,values⟩ := ok
  unfold Markers.add
  by_cases skip : k = legacy
  · rw [ite_eq_left skip]
    exact ⟨parent,extensible,empty,values⟩
  rw [ite_eq_right skip]
  refine ⟨parent,extensible,?_,?_⟩
  · have ne : Key.string legacy ≠ .string k := by intro eq; cases eq; exact skip rfl
    rw [Object.own_put_other _ ne]
    exact empty
  · intro name d hit
    by_cases eq : name = k
    · subst name
      rw [Object.own_put] at hit
      exact (Option.some.inj hit).symm
    · have ne : Key.string name ≠ .string k := by intro same; cases same; exact eq rfl
      rw [Object.own_put_other _ ne] at hit
      exact values name d hit

theorem Good.write (ok : Good o) (k : Text) :
    Set call (world o) 0 (.string k) yes (.object 0) 2 (.normal true,world (add o k)) := by
  obtain ⟨parent,extensible,empty,values⟩ := ok
  unfold add
  by_cases skip : k = legacy
  · rw [ite_eq_left skip]
    subst k
    exact ⟨some ⟨1,.accessor (some 2) (some 3) false true⟩,
      .parent rfl empty parent (.own rfl rfl),.setter⟩
  rw [ite_eq_right skip]
  cases found : o.own (.string k) with
  | none =>
    have ne : Key.string k ≠ .string legacy := by intro same; cases same; exact skip rfl
    have miss : proto.own (.string k) = none := by
      unfold proto
      rw [Object.own_put_other _ ne]
      rfl
    exact ⟨none,.parent rfl found parent (.missing rfl miss rfl),
      .absent (.create rfl found extensible)⟩
  | some d =>
    cases values k d found
    exact ⟨some ⟨0,.fresh yes⟩,.own rfl found,.data (.replace rfl found)⟩

inductive Writes : Object → List Text → Object → Prop where
  | done {a : Object} : Writes a [] a
  | next {a b t : Object} {key ks} :
      Set call (world a) 0 (.string key) yes (.object 0) 2 (.normal true,world b) →
      Writes b ks t → Writes a (key::ks) t

theorem accumulated {ks : List Text} (ok : Good o) :
    ∃ t, Writes o ks t ∧ ∀ k, k ≠ legacy → o.own (.string k) = some (.fresh yes) ∨
      k ∈ ks → t.own (.string k) = some (.fresh yes) := by
  induction ks generalizing o with
  | nil =>
    refine ⟨o,.done,?_⟩
    intro k _ seen
    cases seen with
    | inl hit => exact hit
    | inr miss => cases miss
  | cons name ns ih =>
    obtain ⟨t,tail,keeps⟩ := ih (ok.maintained name)
    refine ⟨t,.next (ok.write name) tail,?_⟩
    intro k safe seen
    apply keeps k safe
    by_cases same : k = name
    · subst name
      left
      rw [add,ite_eq_right safe,Object.own_put]
    cases seen with
    | inl hit =>
      left
      unfold add
      by_cases skip : name = legacy
      · rw [ite_eq_left skip]
        exact hit
      have ne : Key.string k ≠ .string name := by intro eq; cases eq; exact same rfl
      rw [ite_eq_right skip,Object.own_put_other _ ne]
      exact hit
    | inr inside =>
      cases inside with
      | head => exact False.elim (same rfl)
      | tail _ mem => exact .inr mem

theorem marked (ks : List Text) :
    ∃ t, Writes blank ks t ∧ ∀ k ∈ ks, k ≠ legacy →
      Get call (world t) 0 (.string k) (.object 0) 1 (.normal yes,world t) := by
  obtain ⟨t,steps,all⟩ := accumulated (ks := ks) initial
  refine ⟨t,steps,fun k seen safe => ?_⟩
  exact ⟨some ⟨0,.fresh yes⟩,.own rfl (all k safe (.inr seen)),.data⟩

end JsProof.Objects.Markers
