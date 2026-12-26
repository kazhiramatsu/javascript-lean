import Test262ModuleSource

/-!
ECMA-262 (2025) §16.2.1.7.2.2 ResolveExport. Explicit exports have
priority over star exports. Cycles are cut on the pair (module, name).
Two paths to one binding agree even if the intervening modules differ.
The evaluator is bounded. The logical derivation does not mention fuel.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Modules

structure Query where
  owner : String
  name : String
  deriving Repr, DecidableEq

structure Binding where
  owner : String
  localName : String
  deriving Repr, DecidableEq

inductive Resolution where
  | absent
  | found (binding : Binding)
  | ambiguous
  deriving Repr, DecidableEq

def merge : Resolution → Resolution → Resolution
  | .ambiguous, _ | _, .ambiguous => .ambiguous
  | .absent, r | r, .absent => r
  | .found a, .found b => if a = b then .found a else .ambiguous

theorem same_binding (a : Binding) : merge (.found a) (.found a) = .found a := by
  simp [merge]

theorem collision {a b : Binding} (h : a ≠ b) :
    merge (.found a) (.found b) = .ambiguous := by simp [merge, h]

theorem merge_comm (a b : Resolution) : merge a b = merge b a := by
  cases a <;> cases b <;> try rfl
  rename_i x y
  by_cases h : x = y
  · subst y; rfl
  · simp [merge, h, Ne.symm h]

theorem absent_left (r : Resolution) : merge .absent r = r := by cases r <;> rfl
theorem absent_right (r : Resolution) : merge r .absent = r := by cases r <;> rfl
theorem ambiguous_left (r : Resolution) : merge .ambiguous r = .ambiguous := by cases r <;> rfl
theorem ambiguous_right (r : Resolution) : merge r .ambiguous = .ambiguous := by cases r <;> rfl

theorem merge_assoc (a b c : Resolution) : merge (merge a b) c = merge a (merge b c) := by
  cases a <;> cases b <;> cases c <;>
    try simp only [absent_left, absent_right, ambiguous_left, ambiguous_right]
  rename_i x y z
  by_cases xy : x = y
  · subst y
    by_cases xz : x = z
    · subst z; simp [merge]
    · simp [merge, xz]
  · by_cases yz : y = z
    · subst z; simp [merge, xy]
    · simp [merge, xy, yz]

inductive Goal where
  | query (seen : List Query) (q : Query)
  | stars (seen : List Query) (name : String) (requests : List Request)
  deriving Repr

inductive Plan where
  | answer (r : Resolution)
  | follow (next : Goal)
  | combine (head tail : Goal)
  deriving Repr

def named (seen : List Query) (q : Query) (m : Record) : Plan :=
  let more := q :: seen
  match m.exports.find? (fun e => e.name == q.name) with
  | some ⟨_, .own x⟩ => .answer (.found ⟨q.owner, x⟩)
  | some ⟨_, .forward request x⟩ => .follow (.query more ⟨request.name, x⟩)
  | none =>
    if q.name == "default" then .answer .absent
    else .follow (.stars more q.name m.stars)

def select (db : Table) : Goal → Option Plan
  | .query seen q =>
    if seen.contains q then some (.answer .absent) else
    (fetch db q.owner).map (named seen q)
  | .stars _ _ [] => some (.answer .absent)
  | .stars seen key (r :: rest) =>
    some (.combine (.query seen ⟨r.name, key⟩) (.stars seen key rest))

def resolve (db : Table) : Nat → Goal → Option Resolution
  | 0, _ => none
  | n+1, g =>
    match select db g with
    | none => none
    | some (.answer a) => some a
    | some (.follow next) => resolve db n next
    | some (.combine first rest) =>
      match resolve db n first, resolve db n rest with
      | some a, some b => some (merge a b)
      | _, _ => none

inductive Resolves (db : Table) : Goal → Resolution → Prop where
  | answer : select db g = some (.answer r) → Resolves db g r
  | follow : select db g = some (.follow next) → Resolves db next r → Resolves db g r
  | combine : select db g = some (.combine head tail) →
      Resolves db head left → Resolves db tail right → Resolves db g (merge left right)

theorem resolve_sound {db fuel g r} (h : resolve db fuel g = some r) : Resolves db g r := by
  induction fuel generalizing g r with
  | zero => cases h
  | succ n ih =>
    cases seen : select db g with
    | none => simp [resolve, seen] at h
    | some p =>
      cases p with
      | answer a =>
        simp [resolve, seen] at h
        subst r
        exact .answer seen
      | follow next =>
        simp [resolve, seen] at h
        exact .follow seen (ih h)
      | combine first rest =>
        cases left : resolve db n first with
        | none => simp [resolve, seen, left] at h
        | some a =>
          cases right : resolve db n rest with
          | none => simp [resolve, seen, left, right] at h
          | some b =>
            simp [resolve, seen, left, right] at h
            subst r
            exact .combine seen (ih left) (ih right)

theorem Resolves.stable {db g r} (h : Resolves db g r) :
    ∃ k, ∀ n, k ≤ n → resolve db n g = some r := by
  induction h with
  | answer plan =>
    refine ⟨1, ?_⟩
    rintro (_ | n) enough
    · cases enough
    · simp [resolve, plan]
  | follow plan _ ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k+1, ?_⟩
    rintro (_ | n) enough
    · cases enough
    · simp [resolve, plan, hk n (Nat.le_of_succ_le_succ enough)]
  | combine plan _ _ hl hr =>
    obtain ⟨l, left⟩ := hl
    obtain ⟨r, right⟩ := hr
    refine ⟨max l r + 1, ?_⟩
    rintro (_ | n) enough
    · cases enough
    · have bound := Nat.le_of_succ_le_succ enough
      simp [resolve, plan, left n (Nat.le_trans (Nat.le_max_left _ _) bound),
        right n (Nat.le_trans (Nat.le_max_right _ _) bound)]

theorem Resolves.unique {db g a b} (ha : Resolves db g a) (hb : Resolves db g b) : a = b := by
  obtain ⟨l, left⟩ := ha.stable
  obtain ⟨r, right⟩ := hb.stable
  exact Option.some.inj ((left _ (Nat.le_max_left l r)).symm.trans (right _ (Nat.le_max_right l r)))

theorem resolves_iff {db g r} : Resolves db g r ↔ ∃ fuel, resolve db fuel g = some r := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.stable
    exact ⟨k, hk k (Nat.le_refl k)⟩
  · rintro ⟨_, found⟩
    exact resolve_sound found

theorem default_excluded {db owner m seen}
    (fetched : fetch db owner = some m)
    (noDefault : m.exports.find? (fun e => e.name == "default") = none) :
    Resolves db (.query seen ⟨owner,"default"⟩) .absent := by
  apply Resolves.answer
  rw [select]
  split
  · rfl
  · rw [fetched, Option.map_some, named]
    dsimp only
    rw [noDefault]
    rfl

theorem cycle_absent {db : Table} {seen : List Query} {q : Query}
    (cycle : seen.contains q = true) : Resolves db (.query seen q) .absent := by
  exact .answer (by simp only [select, cycle, ite_true])

end JsProof.Test262.Modules
