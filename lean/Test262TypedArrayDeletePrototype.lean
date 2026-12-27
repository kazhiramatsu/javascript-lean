import Test262TypedArrayOrdinaryReplay
import ObjectKeys

/-! Preparatory writes to the common prototype. Computed properties in
a defineProperties descriptor object are processed in OwnPropertyKeys
order. The projected getter identity can be reused only because every
previous trap is configurable and its identity is unobservable. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayDelete
open Objects
open Values (Datum)
open TypedArrayIndex (Classified)
open TypedArrayOrdinary (Store)

def trap (id : ObjectId) : Objects.Properties.Fields :=
  {getter := some (some id), configurable := some true}

def description (keys : List Key) : Object :=
  {properties := keys.map (fun k => (k,Descriptor.fresh (.object 5)))}

def order (keys : List Key) := (description keys).ownKeys

theorem ordered (keys : List Key) :
    (order keys).Pairwise (fun a b => a.rank ≤ b.rank) := (description keys).ownKeys_sorted

theorem refresh {o : Object} {key : Key} {old : ObjectId}
    (hit : o.own key = some (.accessor (some old) none false true)) (fresh : ObjectId) :
    ∃ t, Objects.Properties.Applied o key (trap fresh) t ∧
      t.own key = some (.accessor (some fresh) none false true) := by
  let d := Descriptor.accessor (some fresh) none false true
  refine ⟨Objects.Properties.install o key d,Objects.Properties.define_iff.mp ?_,
    Objects.Properties.install_own o key d⟩
  rw [Objects.Properties.update_iff hit]
  exact ⟨rfl,.inl rfl,rfl⟩

def plant (o : Object) : List Key → Option Object
  | [] => some o
  | k :: ks => do
    let some (.numeric _) := TypedArrayIndex.route k | none
    let t ← Objects.Properties.define o k (trap 4)
    plant t ks

inductive Planted : Object → List Key → Object → Prop where
  | nil : Planted o [] o
  | cons : Classified k (.numeric n) → Objects.Properties.Applied o k (trap 4) t →
      Planted t ks u → Planted o (k :: ks) u

theorem planted_iff : plant o keys = some t ↔ Planted o keys t := by
  constructor
  · intro ok
    induction keys generalizing o with
    | nil => cases ok;exact .nil
    | cons k ks ih =>
      rw [plant] at ok
      cases kind : TypedArrayIndex.route k with
      | none => rw [kind] at ok;cases ok
      | some r =>
        rw [kind] at ok
        cases r with
        | ordinary => cases ok
        | numeric n =>
          obtain ⟨_,installed,rest⟩ := Assign.bind_some_iff.mp ok
          exact .cons (TypedArrayIndex.classified_iff.mp kind)
            (Objects.Properties.define_iff.mp installed) (ih rest)
  · intro yes
    induction yes with
    | nil => rfl
    | cons kind installed _ ih =>
      rw [plant,kind.run,Objects.Properties.define_iff.mpr installed]
      exact ih

inductive Seed where
  | empty
  | named (key : Key) (value : Datum)
  | traps (keys : List Key)
  deriving Repr, Lean.ToExpr

def Seed.install (o : Object) : Seed → Option Object
  | .empty => some o
  | .named k v =>
    if TypedArrayOrdinary.allowed k then
      Objects.Properties.define o k (.full (.fresh (.primitive v)))
    else none
  | .traps keys => plant o (order keys)

inductive Installed (o : Object) : Seed → Object → Prop where
  | empty : Installed o .empty o
  | named : TypedArrayOrdinary.allowed k = true →
      Objects.Properties.Applied o k (.full (.fresh (.primitive v))) t →
      Installed o (.named k v) t
  | traps : Planted o (order keys) t → Installed o (.traps keys) t

theorem installed_iff : Seed.install o p = some t ↔ Installed o p t := by
  constructor
  · intro ok
    cases p with
    | empty => cases ok;exact .empty
    | traps => exact .traps (planted_iff.mp ok)
    | named k v =>
      rw [Seed.install] at ok
      cases guarded : TypedArrayOrdinary.allowed k with
      | false => rw [guarded] at ok;cases ok
      | true => rw [guarded] at ok;exact .named guarded (Objects.Properties.define_iff.mp ok)
  · intro spec
    cases spec with
    | empty => rfl
    | traps ok => exact planted_iff.mpr ok
    | named permit ok =>
      rw [Seed.install,ite_eq_left permit]
      exact Objects.Properties.define_iff.mpr ok

def frame (o : Object) : Store :=
  let h := TypedArrayOrdinary.start.setNode 2 o
  (TypedArrayOrdinary.prepare h (.function false .raises)).2

def seed (p : Seed) : Option Store := do
  let o ← p.install {}
  if p.install o = some o then some (frame o) else none

theorem seed_iff :
    seed p = some h ↔ ∃ o, Installed {} p o ∧ Installed o p o ∧ h = frame o := by
  constructor
  · intro ok
    obtain ⟨o,hit,init⟩ := Assign.bind_some_iff.mp ok
    by_cases same : p.install o = some o
    · rw [ite_eq_left same] at init
      exact ⟨o,installed_iff.mp hit,installed_iff.mp same,(Option.some.inj init).symm⟩
    rw [ite_eq_right same] at init;cases init
  · rintro ⟨o,first,again,rfl⟩
    rw [seed,installed_iff.mpr first]
    change (if _ then _ else _) = _
    rw [ite_eq_left (installed_iff.mpr again)]

end JsProof.Test262.TypedArrayDelete
