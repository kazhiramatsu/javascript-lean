import ObjectDynamicFunction

/-! Simple formal parameters. Strict code excludes duplicate names
and both restricted binding identifiers. The strictness of code
compiled by Function depends only on the generated body. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.DynamicFunction.Formals

def contains (x : String) : List String → Bool
  | [] => false
  | y::ys => decide (x = y) || contains x ys

theorem contains_iff (x : String) (xs : List String) :
    contains x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨fun bad => (by cases bad),fun bad => (by cases bad)⟩
  | cons y ys ih =>
    rw [contains,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]

def conflict : List String → Bool
  | [] => false
  | x::xs => decide (x = "eval") || decide (x = "arguments") ||
      contains x xs || conflict xs

inductive Conflict : List String → Prop where
  | eval : Conflict ("eval"::xs)
  | arguments : Conflict ("arguments"::xs)
  | repeated : x ∈ xs → Conflict (x::xs)
  | later : Conflict xs → Conflict (x::xs)

theorem conflict_iff (xs : List String) : conflict xs = true ↔ Conflict xs := by
  induction xs with
  | nil => exact ⟨fun bad => (by cases bad),fun bad => (by cases bad)⟩
  | cons x xs ih =>
    rw [conflict,Bool.or_eq_true,Bool.or_eq_true,Bool.or_eq_true,decide_eq_true_eq,
      decide_eq_true_eq,contains_iff,ih]
    constructor
    · rintro (((rfl|rfl)|repeated)|later)
      · exact .eval
      · exact .arguments
      · exact .repeated repeated
      · exact .later later
    · intro ok
      cases ok with
      | eval => exact .inl (.inl (.inl rfl))
      | arguments => exact .inl (.inl (.inr rfl))
      | repeated found => exact .inl (.inr found)
      | later bad => exact .inr bad

def rejects (directive : Bool) (names : List String) (withStatement : Bool) :=
  directive && (conflict names || withStatement)

theorem rejects_iff (directive : Bool) (names : List String) (withStatement : Bool) :
    rejects directive names withStatement = true ↔
    directive = true ∧ (Conflict names ∨ withStatement = true) := by
  rw [rejects,Bool.and_eq_true,Bool.or_eq_true,conflict_iff]

theorem sloppy (names : List String) (withStatement : Bool) :
    rejects false names withStatement = false := rfl

theorem duplicate (x : String) (ys : List String) (found : x ∈ ys) (withStatement : Bool) :
    rejects true (x::ys) withStatement = true :=
  (rejects_iff ..).mpr ⟨rfl,.inl (.repeated found)⟩

end JsProof.Objects.DynamicFunction.Formals
