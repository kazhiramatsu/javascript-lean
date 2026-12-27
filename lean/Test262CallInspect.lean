import Test262CallSyntax

/-! A simple empty formal list has an empty parameter map in both
Script modes. Only length and decimal indices can be observed in the
body. A missing numeric property reads undefined in the fresh realm. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.ArgumentCalls
open Objects

def Property.key : Property → Key
  | .length => Assign.lengthKey
  | .index n => Assign.indexKey n

def Property.valid : Property → Prop
  | .length => True
  | .index i => i < Arrays.maxLength

def Property.allowed : Property → Bool
  | .length => true
  | .index i => decide (i < Arrays.maxLength)

def read (o : Object) (key : Property) : Option V :=
  match o.own key.key with
  | none => some .undef
  | some (.data v ..) => some v
  | _ => none

def expectedAt (xs : List V) : Property → V
  | .length => .primitive (.number (.ofNat xs.length))
  | .index i => (Arguments.atIndex xs i).getD .undef

def Check.ok (o : Object) (c : Check) : Bool :=
  c.key.allowed && (read o c.key).any (fun v => Properties.same v c.expected)

def checked (xs : List V) (probes : List Check) : Bool :=
  decide (xs.length ≤ Arrays.maxLength) && probes.all (Check.ok (Arguments.visible 0 xs))

def Checked (xs : List V) (probes : List Check) : Prop :=
  xs.length ≤ Arrays.maxLength ∧ ∀ c ∈ probes, c.key.valid ∧ expectedAt xs c.key = c.expected

variable {xs : List V} {probes : List Check} {k : Property}

theorem allowed_iff : k.allowed = true ↔ k.valid := by
  cases k with
  | length => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | index i => exact decide_eq_true_iff

theorem read_visible (small : xs.length ≤ Arrays.maxLength) (valid : k.valid) :
    read (Arguments.visible 0 xs) k = some (expectedAt xs k) := by
  cases k with
  | length =>
    rw [read,Property.key,Arguments.initial_length]
    rfl
  | index i =>
    rw [read,Property.key,Arguments.initial_index _ _ _ small valid,expectedAt]
    cases Arguments.atIndex xs i <;> rfl

theorem check_iff {c : Check} (small : xs.length ≤ Arrays.maxLength) :
    c.ok (Arguments.visible 0 xs) = true ↔ c.key.valid ∧ expectedAt xs c.key = c.expected := by
  rw [Check.ok,Bool.and_eq_true,allowed_iff]
  constructor
  · rintro ⟨valid,ok⟩
    rw [read_visible small valid,Option.any_some,Properties.same_iff] at ok
    exact ⟨valid,ok⟩
  · rintro ⟨valid,eq⟩
    refine ⟨valid,?_⟩
    rw [read_visible small valid,Option.any_some,Properties.same_iff]
    exact eq

theorem every {α : Type} {ls : List α} {f : α → Bool} :
    ls.all f = true ↔ ∀ x ∈ ls, f x = true := by
  induction ls with
  | nil => exact ⟨fun _ _ mem => (by cases mem),fun _ => rfl⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true]
    constructor
    · intro both y mem
      cases mem with
      | head => exact both.1
      | tail _ old => exact ih.mp both.2 y old
    · intro all
      exact ⟨all x (.head _),ih.mpr fun _ mem => all _ (.tail _ mem)⟩

theorem checked_iff : checked xs probes = true ↔ Checked xs probes := by
  rw [checked,Bool.and_eq_true,decide_eq_true_eq,every]
  exact ⟨fun h => ⟨h.1,fun c mem => (check_iff h.1).mp (h.2 c mem)⟩,
    fun h => ⟨h.1,fun c mem => (check_iff h.1).mpr (h.2 c mem)⟩⟩

theorem Checked.length {v : V} (ok : Checked xs probes) (asked : Check.mk .length v ∈ probes) :
    v = .primitive (.number (.ofNat xs.length)) := (ok.2 _ asked).2.symm

theorem Checked.index {i : Nat} {v : V} (ok : Checked xs probes)
    (asked : Check.mk (.index i) v ∈ probes) :
    i < Arrays.maxLength ∧ v = (Arguments.atIndex xs i).getD .undef :=
  ⟨(ok.2 _ asked).1,(ok.2 _ asked).2.symm⟩

theorem Checked.visible {c : Check} (ok : Checked xs probes) (asked : c ∈ probes) :
    read (Arguments.visible 0 xs) c.key = some c.expected := by
  rw [read_visible ok.1 (ok.2 _ asked).1,(ok.2 _ asked).2]

end JsProof.Test262.ArgumentCalls
