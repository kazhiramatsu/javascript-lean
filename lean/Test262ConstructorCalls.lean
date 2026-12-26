import Test262ConstructorValues

/-! ECMA-262 (2025) §§7.2.4, 13.3.5.1.1, 18 and 28.1.2.
The table lists built-in functions that are ordinary methods under §18.
It excludes constructors and any function with a special [[Construct]]
definition. Resolving one path requires a unique entry in that table. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Constructors
open Properties Values

private def matchesPath (names : List String) (entry : Method) : Bool :=
  decide (entry.owner ≠ [] ∧ entry.key ≠ "constructor" ∧ entry.owner ++ [entry.key] = names)

def Binds (table : Table) (names : List String) (entry : Method) : Prop :=
  table.filter (matchesPath names) = [entry]

def lookup (table : Table) (names : List String) : Option Method :=
  match table.filter (matchesPath names) with
  | [entry] => some entry
  | _ => none

theorem lookup_iff {table : Table} {names : List String} {entry : Method} :
    lookup table names = some entry ↔ Binds table names entry := by
  unfold lookup Binds
  cases table.filter (matchesPath names) with
  | nil => exact ⟨fun bad => (by cases bad),fun bad => (by cases bad)⟩
  | cons first rest =>
    cases rest with
    | nil => exact ⟨fun hit => (by cases hit; rfl),fun hit => (by cases hit; rfl)⟩
    | cons => exact ⟨fun bad => (by cases bad),fun bad => (by cases bad)⟩

theorem Binds.member {table : Table} {names : List String} {entry : Method}
    (hit : Binds table names entry) :
    entry ∈ table ∧ entry.owner ≠ [] ∧ entry.key ≠ "constructor" ∧
      entry.owner ++ [entry.key] = names := by
  have found : entry ∈ table.filter (matchesPath names) := by
    rw [hit]; exact .head _
  obtain ⟨mem,checked⟩ := List.mem_filter.mp found
  exact ⟨mem,of_decide_eq_true checked⟩

theorem Binds.unique {table : Table} {names : List String} {a b : Method}
    (left : Binds table names a) (right : Binds table names b) : a = b :=
  Option.some.inj ((lookup_iff.mpr left).symm.trans (lookup_iff.mpr right))

-- The ordinary target inside harness/isConstructor.js is a normal
-- function expression. The argument under test is a method of the table.
inductive Callable where
  | ordinary
  | method (entry : Method)
  deriving Repr

inductive Constructible : Callable → Prop where
  | ordinary : Constructible .ordinary

def isConstructor : Callable → Bool
  | .ordinary => true
  | .method _ => false

theorem isConstructor_iff (f : Callable) :
    isConstructor f = true ↔ Constructible f := by
  cases f with
  | ordinary => exact ⟨fun _ => .ordinary,fun _ => rfl⟩
  | method => exact ⟨fun bad => (by cases bad),fun bad => (by cases bad)⟩

theorem method_not_constructor (entry : Method) : ¬ Constructible (.method entry) := by
  intro ctor
  cases ctor

-- Only the preliminary Reflect.construct checks. On an invalid newTarget
-- no argument-list conversion, prototype access or constructor call occurs.
inductive Gate where
  | invalidTarget | invalidNewTarget | proceed
  deriving Repr

def reflectConstructGate (target newTarget : Callable) : Gate :=
  if !isConstructor target then .invalidTarget
  else if !isConstructor newTarget then .invalidNewTarget else .proceed

theorem reflect_rejects (entry : Method) :
    reflectConstructGate .ordinary (.method entry) = .invalidNewTarget := rfl

inductive HelperReturns (f : Callable) : Bool → Prop where
  | caught : reflectConstructGate .ordinary f = .invalidNewTarget → HelperReturns f false
  | constructed : f = .ordinary → HelperReturns f true

theorem helper_false (entry : Method) : HelperReturns (.method entry) false :=
  .caught (reflect_rejects entry)

theorem helper_exact {entry : Method} {answer : Bool}
    (run : HelperReturns (.method entry) answer) : answer = false := by
  cases run with
  | caught => rfl
  | constructed eq => cases eq

def Probe.asserted (form : Probe) (answer : Bool) : Prop :=
  match form with
  | .sameValue => Harness.Returns (some true) (.flag answer) (.flag false)
  | .negated => Harness.Returns none (.flag (!answer)) .undef

theorem Probe.asserts_false (form : Probe) : form.asserted false := by
  cases form
  · exact .sameValue ((Harness.same_iff _ _).mpr rfl)
  · exact .assertTrue

def PassedProbe (table : Table) (form : Probe) (target : Path) : Prop :=
  ∃ entry answer, Binds table target.names entry ∧
    HelperReturns (.method entry) answer ∧ form.asserted answer

theorem probe_iff (table : Table) (form : Probe) (target : Path) :
    (lookup table target.names).isSome = true ↔ PassedProbe table form target := by
  constructor
  · intro ok
    cases hit : lookup table target.names with
    | none => rw [hit] at ok; cases ok
    | some entry =>
      exact ⟨entry,false,lookup_iff.mp hit,helper_false entry,form.asserts_false⟩
  · rintro ⟨entry,_,bound,_⟩
    rw [lookup_iff.mpr bound]; rfl

-- EvaluateNew processes all argument expressions before IsConstructor.
-- The relation only describes this rejection path. No method call or
-- user-defined conversion is admitted as an alternate source of TypeError.
inductive EvaluateNew (table : Table) (now : Number) (a : Attempt) (start : Nat) :
    Objects.Completion Unit → Nat → Prop where
  | rejects :
    Resolves now a.setup a.target names →
    Binds table names entry →
    Arguments start a.arguments actual stop →
    ¬ Constructible (.method entry) →
    EvaluateNew table now a start .typeError stop

def Attempt.check (table : Table) (a : Attempt) : Bool :=
  ((resolve a.setup a.target).bind (lookup table)).isSome

theorem Attempt.run {table : Table} {a : Attempt} (ok : a.check table = true)
    (now : Number) (start : Nat) :
    EvaluateNew table now a start .typeError (evaluate start a.arguments).2 := by
  unfold check at ok
  cases path : resolve a.setup a.target with
  | none => rw [path] at ok; cases ok
  | some names =>
    simp only [path,Option.bind_some] at ok
    cases hit : lookup table names with
    | none => rw [hit] at ok; cases ok
    | some entry =>
      exact .rejects ((resolve_iff now).mp path) (lookup_iff.mp hit)
        (evaluate_steps _ _) (method_not_constructor _)

theorem EvaluateNew.checked {table : Table} {a : Attempt} {now : Number}
    {start stop : Nat} {out : Objects.Completion Unit} (ev : EvaluateNew table now a start out stop) :
    a.check table = true := by
  cases ev with
  | rejects path bound _ _ =>
    rw [Attempt.check,(resolve_iff now).mpr path,Option.bind_some,lookup_iff.mpr bound]; rfl

theorem EvaluateNew.result {table : Table} {a : Attempt} {now : Number}
    {start stop : Nat} {out : Objects.Completion Unit} (ev : EvaluateNew table now a start out stop) :
    out = .typeError ∧ stop = (evaluate start a.arguments).2 := by
  cases ev with
  | rejects _ _ arguments _ =>
    rw [arguments_iff.mp arguments]
    exact ⟨rfl,rfl⟩

end JsProof.Test262.Constructors
