import ObjectKeys

/-! ECMA-262 (2025), §§10.5.5, 10.5.8, 10.5.9 and 10.5.11.
The target is ordinary. A reported descriptor has already been completed,
and a key result has already been converted to a list of property keys.
The checks observe the target after the trap. Numeric values have one
canonical NaN and distinct signed zeros, as required for SameValue. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Proxies

private def has (k : Key) : List Key → Bool
  | [] => false
  | x :: xs => decide (k = x) || has k xs

private theorem has_iff (k : Key) (xs : List Key) : has k xs = true ↔ k ∈ xs := by
  induction xs with
  | nil => exact ⟨fun bad => (by cases bad),fun bad => (by cases bad)⟩
  | cons x xs ih => rw [has,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]

private def unique : List Key → Bool
  | [] => true
  | k :: rest => !has k rest && unique rest

theorem unique_iff (xs : List Key) : unique xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons k ks ih =>
    rw [unique,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,Ne,has_iff,ih,List.nodup_cons]

private theorem all_iff (xs : List Key) (p : Key → Bool) :
    xs.all p = true ↔ ∀ k, k ∈ xs → p k = true := by
  induction xs with
  | nil => exact ⟨fun _ _ bad => (by cases bad),fun _ => rfl⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨head,tail⟩ k mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact head
      · exact tail k later
    · intro every
      exact ⟨every _ (.head _),fun _ mem => every _ (.tail _ mem)⟩

def omittable (o : Object) (k : Key) : Bool :=
  o.extensible && (o.own k).any Descriptor.configurable

def honorsKeys (o : Object) (xs : List Key) : Bool :=
  unique xs &&
    o.ownKeys.all (fun k => omittable o k || has k xs) &&
    xs.all (fun k => o.extensible || (o.own k).isSome)

theorem honorsKeys_iff (o : Object) (xs : List Key) :
    honorsKeys o xs = true ↔ xs.Nodup ∧
      (∀ k, k ∈ o.ownKeys → omittable o k = true ∨ k ∈ xs) ∧
      (∀ k, k ∈ xs → o.extensible = true ∨ k ∈ o.ownKeys) := by
  rw [honorsKeys,Bool.and_eq_true,Bool.and_eq_true,unique_iff,all_iff,all_iff]
  constructor
  · rintro ⟨⟨unique,required⟩,extra⟩
    refine ⟨unique,?_,?_⟩
    · intro k hit
      have ok := required k hit
      rw [Bool.or_eq_true,has_iff] at ok
      exact ok
    · intro k hit
      have ok := extra k hit
      rw [Bool.or_eq_true,← Object.mem_ownKeys] at ok
      exact ok
  · rintro ⟨unique,required,extra⟩
    refine ⟨⟨unique,?_⟩,?_⟩
    · intro k hit
      rw [Bool.or_eq_true,has_iff]
      exact required k hit
    · intro k hit
      rw [Bool.or_eq_true,← Object.mem_ownKeys]
      exact extra k hit

theorem closed_keys {o : Object} {xs : List Key} (closed : o.extensible = false) :
    honorsKeys o xs = true ↔ xs.Nodup ∧ ∀ k, k ∈ xs ↔ k ∈ o.ownKeys := by
  rw [honorsKeys_iff]
  constructor
  · rintro ⟨uniq,required,extra⟩
    refine ⟨uniq,?_⟩
    intro k
    constructor
    · intro hit
      exact (extra k hit).resolve_left (fun eq => Bool.noConfusion (closed.symm.trans eq))
    · intro hit
      refine (required k hit).resolve_left ?_
      rw [omittable,closed]
      intro bad
      cases bad
  · exact fun ⟨uniq,both⟩ => ⟨uniq,fun k hit => .inr ((both k).mpr hit),
      fun k hit => .inr ((both k).mp hit)⟩

theorem fixed_key {o : Object} {k : Key} {d : Descriptor} {xs : List Key}
    (entry : o.own k = some d) (fixed : d.configurable = false)
    (ok : honorsKeys o xs = true) : k ∈ xs := by
  have present := (o.mem_ownKeys k).mpr (by rw [entry]; rfl)
  rcases ((honorsKeys_iff _ _).mp ok).2.1 k present with allowed | found
  · have permitted := (Bool.and_eq_true _ _).mp allowed
    rw [entry] at permitted
    exact False.elim (Bool.noConfusion (fixed.symm.trans permitted.2))
  · exact found

-- The trap-specific descriptor conditions are combined with ordinary
-- compatibility for complete descriptors. A non-configurable writable
-- property cannot be reported as non-writable by the proxy.
def compatible (old proposed : Descriptor) : Bool :=
  if old.configurable then proposed.configurable else
  !proposed.configurable && decide (old.enumerable = proposed.enumerable) &&
  match old, proposed with
  | .data x w .., .data y w' .. => decide (w = w') && (w || decide (x = y))
  | .accessor g s .., .accessor g' s' .. => decide (g = g') && decide (s = s')
  | _, _ => false

def honorsOwn (o : Object) (k : Key) (proposal : Option Descriptor) : Bool :=
  match o.own k, proposal with
  | none, none => true
  | some old, none => old.configurable && o.extensible
  | none, some d => o.extensible && d.configurable
  | some old, some d => compatible old d

theorem hide_iff {o : Object} {k : Key} {old : Descriptor} (entry : o.own k = some old) :
    honorsOwn o k none = true ↔ old.configurable = true ∧ o.extensible = true := by
  simp only [honorsOwn,entry,Bool.and_eq_true]

theorem introduce_iff {o : Object} {k : Key} (missing : o.own k = none) (d : Descriptor) :
    honorsOwn o k (some d) = true ↔ o.extensible = true ∧ d.configurable = true := by
  simp only [honorsOwn,missing,Bool.and_eq_true]

theorem frozen_report {o : Object} {k : Key} {x : Value} {e : Bool}
    (entry : o.own k = some (.data x false e false)) {proposal : Option Descriptor}
    (ok : honorsOwn o k proposal = true) : proposal = some (.data x false e false) := by
  unfold honorsOwn at ok
  rw [entry] at ok
  cases proposal with
  | none => cases ok
  | some d =>
    cases d with
    | accessor => simp [compatible,Descriptor.configurable] at ok
    | data y w e' c =>
      change ((!c && decide (e = e')) && (decide (false = w) && (false || decide (x = y)))) = true at ok
      simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.false_or,decide_eq_true_eq] at ok
      obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := ok
      rfl

def honorsRead (value : Value) : Option Descriptor → Bool
  | some (.data old false _ false) => decide (value = old)
  | some (.accessor none _ _ false) => decide (value = .undef)
  | _ => true

def honorsWrite (value : Value) : Option Descriptor → Bool
  | some (.data old false _ false) => decide (value = old)
  | some (.accessor _ none _ false) => false
  | _ => true

theorem frozen_read (x y : Value) (e : Bool) :
    honorsRead y (some (.data x false e false)) = true ↔ y = x := by rw [honorsRead,decide_eq_true_eq]

theorem frozen_write (x y : Value) (e : Bool) :
    honorsWrite y (some (.data x false e false)) = true ↔ y = x := by rw [honorsWrite,decide_eq_true_eq]

theorem frozen_numbers (x y : Values.Number) (e : Bool) :
    honorsWrite (.primitive (.number y)) (some (.data (.primitive (.number x)) false e false)) =
      y.sameValue x := by
  rw [Bool.eq_iff_iff,frozen_write,Values.Number.sameValue_iff]
  exact ⟨fun eq => Values.Datum.number.inj (Value.primitive.inj eq),fun eq => by cases eq; rfl⟩

end JsProof.Objects.Proxies
