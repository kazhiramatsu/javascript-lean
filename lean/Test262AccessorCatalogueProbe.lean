import Test262AccessorCatalogueAccess

/-!
A branch tests strict equality or inequality of a typeof string. A false test produces NormalCompletion(undefined), skips the throw and preserves the ordinary realm. This holds even if an unexecuted diagnostic would read a different object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AccessorCatalogue
open Values (Text Number)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor Key Heap)
open IntrinsicType (Path Callability typeOf)


/-- The failure branch always throws Test262Error. If it has a secondary
typeof read in the diagnostic, its path is recorded separately. -/
structure Question where
  path : Path
  unequal : Bool
  expected : Text
  diagnostic : Option Path
  deriving Lean.ToExpr

abbrev Program := List Question

def Question.failure (q : Question) (observed : V) : Bool :=
  let eq := decide (observed = .primitive (.text q.expected))
  if q.unequal then !eq else eq

def Question.Holds (q : Question) (observed : V) : Prop :=
  if q.unequal then observed = .primitive (.text q.expected)
  else observed ≠ .primitive (.text q.expected)

theorem Question.skipped (q : Question) (v : V) :
    q.failure v = false ↔ q.Holds v := by
  unfold failure Holds
  cases q.unequal <;> simp only [Bool.false_eq_true,↓reduceIte,
    Bool.not_eq_false',decide_eq_true_eq,decide_eq_false_iff_not]

variable {S : Type} {h : Heap S} {gl : ObjectId} {calls : Callability}
  {q : Question} {p r : Program}

def one (h : Heap S) (gl : ObjectId) (calls : Callability) (q : Question) : Bool :=
  match resolve h gl q.path with
  | some v => !(q.failure (typeOf calls v))
  | none => false

def Satisfied (h : Heap S) (gl : ObjectId) (calls : Callability) (q : Question) : Prop :=
  ∃ v, Resolved h gl q.path v ∧ q.Holds (typeOf calls v)

theorem one_iff : one h gl calls q = true ↔ Satisfied h gl calls q := by
  constructor
  · intro ok
    unfold one at ok
    cases found : resolve h gl q.path with
    | none => rw [found] at ok; cases ok
    | some v =>
      rw [found] at ok
      exact ⟨v,resolve_iff.mp found,(q.skipped _).mp (by exact (Bool.not_eq_true' _).mp ok)⟩
  · rintro ⟨v,resolved,eq⟩
    rw [one,resolve_iff.mpr resolved]
    exact (Bool.not_eq_true' _).mpr ((q.skipped _).mpr eq)

def valid (h : Heap S) (gl : ObjectId) (calls : Callability) : Program → Bool
  | [] => true
  | q :: qs => one h gl calls q && valid h gl calls qs

/-- The final Script completion after a nonempty list of these statements
is normal undefined, in both modes. No diagnostic expression is run. -/
inductive Passed (h : Heap S) (gl : ObjectId) (calls : Callability) : Program → Prop
  | nil : Passed h gl calls []
  | step {q : Question} {p : Program} : Satisfied h gl calls q → Passed h gl calls p → Passed h gl calls (q :: p)

theorem valid_iff : valid h gl calls p = true ↔ Passed h gl calls p := by
  induction p with
  | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons q p ih =>
    rw [valid,Bool.and_eq_true]
    constructor
    · rintro ⟨a,b⟩
      exact .step (one_iff.mp a) (ih.mp b)
    · intro steps
      cases steps with
      | step fromHead rest => exact ⟨one_iff.mpr fromHead,ih.mpr rest⟩

theorem Passed.append (a : Passed h gl calls p) (b : Passed h gl calls r) :
    Passed h gl calls (p ++ r) := by
  induction a with
  | nil => exact b
  | step head _ tail => exact .step head tail

theorem Passed.atSite (steps : Passed h gl calls p) (mem : q ∈ p) :
    Satisfied h gl calls q := by
  induction steps with
  | nil => cases mem
  | step a _ ih =>
    cases mem with
    | head => exact a
    | tail _ mem => exact ih mem

/-- All other properties and object identities may differ if these
resolved references have the same typeof values. -/
theorem Passed.transport {T : Type} {h' : Heap T} {gl' : ObjectId} {calls' : Callability}
    (steps : Passed h gl calls p)
    (seen : ∀ q ∈ p, ∀ v, Resolved h gl q.path v →
      ∃ u, Resolved h' gl' q.path u ∧ typeOf calls' u = typeOf calls v) :
    Passed h' gl' calls' p := by
  induction steps with
  | nil => exact .nil
  | step a _ ih =>
    obtain ⟨v,read,ok⟩ := a
    obtain ⟨u,read',eq⟩ := seen _ (.head _) v read
    exact .step ⟨u,read',eq.symm ▸ ok⟩ (ih fun t mem => seen t (.tail _ mem))

def check (p : Program) := !p.isEmpty && valid realm 0 callable p

end JsProof.Test262.AccessorCatalogue
