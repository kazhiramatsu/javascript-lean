import Test262ThrowerIntrinsicRealm

/-! OrdinaryOwnPropertyKeys retains the order of equal-rank string
properties. Later non-index fields and symbols cannot move another
name between length and name. The checker computes both indices. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ThrowerIntrinsic
open Objects
open PrototypeGlobals (key)
open ProxyCreate (position)

inductive Subject where
  | object | function | prototype | thrower
  deriving Repr, Lean.ToExpr

def Subject.id : Subject → ObjectId
  | .object => PrototypeGlobals.object
  | .function => PrototypeGlobals.function
  | .prototype => PrototypeGlobals.parent
  | .thrower => PrototypeGlobals.thrower

def stringKey : Key → Bool
  | .string _ => true
  | .symbol _ => false

def names (o : Object) := o.ownKeys.filter stringKey

theorem same_rank (ks : List Key) (plain : ∀ k ∈ ks, k.arrayIndex = none) :
    ks.filter stringKey = ks.filter (fun k => decide (k.rank = 4294967295)) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have head : stringKey k = decide (k.rank = 4294967295) := by
      have ok := plain k (.head _)
      cases k with
      | symbol => exact (decide_eq_false (by decide : (4294967296 : Nat) ≠ 4294967295)).symm
      | string s =>
        rw [Key.rank,ok]
        exact (decide_eq_true (rfl : (4294967295 : Nat) = 4294967295)).symm
    exact (List.filter_cons ..).trans (by
      rw [List.filter_cons (p := fun k : Key => decide (k.rank = 4294967295)), head]
      rw [ih (fun x hx => plain x (.tail _ hx))])

def indices (o : Object) : Option (Nat × Nat) := do
  let xs := names o
  let a ← position (key "length") xs
  let b ← position (key "name") xs
  return (a,b)

theorem stable (o : Object) (later : List Key)
    (order : o.creationOrder = key "length" :: key "name" :: later)
    (plain : ∀ k ∈ o.ownKeys, k.arrayIndex = none) : indices o = some (0,1) := by
  unfold indices names
  rw [same_rank _ plain,o.ownKeys_stable,order]
  rfl

def order (s : Subject) : Option (Nat × Nat) := do indices (← realm.node s.id)

theorem relative (s : Subject) : order s = some (0,1) := by cases s <;> rfl

def ordered (s : Subject) (gap : Nat) : Bool :=
  match order s with
  | some (i,j) => j == i+gap
  | none => false

theorem ordered_iff {s : Subject} {gap : Nat} :
    ordered s gap = true ↔ ∃ i j, order s = some (i,j) ∧ j = i+gap := by
  rw [ordered,relative]
  constructor
  · intro ok
    exact ⟨0,1,rfl,Nat.eq_of_beq_eq_true ok⟩
  · rintro ⟨i,j,found,size⟩
    cases found
    rw [size]
    exact Nat.beq_refl _

end JsProof.Test262.ThrowerIntrinsic
