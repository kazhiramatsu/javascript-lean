import Test262SpreadLaws

/-! Whole-source assertion rule for synchronous list expansion. An observed
error must precede delivery. Successful invocations receive all yielded
items in order and check each stated property against those actual values. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SpreadScripts
open Values

theorem copy_preserves (items : List Nat) : copyElements items = items := by
  induction items with
  | nil => rfl
  | cons x xs ih => rw [copyElements,ih]

theorem no_delivery {s : State} {e : Failure} (bad : s.failure = some e) (form : Form) :
    delivered form s = none := by unfold delivered; rw [bad]

theorem delivered_iff (form : Form) (s : State) (args : List Nat) :
    delivered form s = some args ↔ s.failure = none ∧ form ≠ .array ∧ args = s.items := by
  cases status : s.failure with
  | some => rw [no_delivery status]; exact ⟨fun h => (by cases h),fun h => by cases h.1⟩
  | none =>
    cases form with
    | array =>
      unfold delivered
      rw [status]
      exact ⟨fun h => (by cases h),fun h => (h.2.1 rfl).elim⟩
    | apply =>
      unfold delivered
      rw [status]
      dsimp only
      rw [copy_preserves]
      exact ⟨fun h => ⟨rfl,(by intro e; cases e),(Option.some.inj h).symm⟩,
        fun h => congrArg some h.2.2.symm⟩
    | _ =>
      unfold delivered
      rw [status]
      exact ⟨fun h => ⟨rfl,(by intro e; cases e),(Option.some.inj h).symm⟩,
        fun h => congrArg some h.2.2.symm⟩

def Holds (s : State) : Test → Prop
  | .length n => s.items.length = n
  | .index i n => atIndex s.items i = some n
  | .alias => s.alias = true

theorem tests_iff (s : State) (body : List Test) :
    body.all (Test.observe s s.items) = true ↔ ∀ t ∈ body, Holds s t := by
  induction body with
  | nil => exact ⟨fun _ _ h => (by cases h),fun _ => rfl⟩
  | cons x xs ih =>
    have one : x.observe s s.items = true ↔ Holds s x := by
      cases x with
      | alias => rfl
      | _ => exact decide_eq_true_iff
    rw [List.all_cons,Bool.and_eq_true,one,ih]
    constructor
    · rintro ⟨first,rest⟩ t mem
      cases mem with
      | head => exact first
      | tail _ m => exact rest t m
    · intro ok
      exact ⟨ok _ (.head _),fun t h => ok t (.tail _ h)⟩

def Observed (form : Form) (s : State) : Goal → Prop
  | .raises e => s.failure = some e ∧ delivered form s = none
  | .returns body bump count =>
    s.failure = none ∧ form ≠ .array ∧ (∀ t ∈ body, Holds s t) ∧ 0+bump = count

theorem observed_iff (form : Form) (s : State) (goal : Goal) :
    goal.check form s = true ↔ Observed form s goal := by
  cases goal with
  | raises e =>
    exact ⟨fun h => ⟨of_decide_eq_true h,no_delivery (of_decide_eq_true h) form⟩,
      fun h => decide_eq_true h.1⟩
  | returns body bump count =>
    rw [Goal.check,Observed]
    constructor
    · intro ok
      cases got : delivered form s with
      | none => rw [got] at ok; cases ok
      | some args =>
        obtain ⟨normal,called,rfl⟩ := (delivered_iff _ _ _).mp got
        rw [got] at ok
        obtain ⟨tests,expected⟩ := Bool.and_eq_true _ _ |>.mp ok
        exact ⟨normal,called,(tests_iff _ _).mp tests,of_decide_eq_true expected⟩
    · rintro ⟨normal,called,tests,expected⟩
      rw [(delivered_iff form s s.items).mpr ⟨normal,called,rfl⟩]
      exact (Bool.and_eq_true _ _).mpr ⟨(tests_iff _ _).mpr tests,decide_eq_true expected⟩

def Successful (stmt : Statement) : Prop :=
  ∃ s, Evaluates stmt.setup {} stmt.slots s ∧ s.items.length ≤ 4294967295 ∧
    Observed stmt.form s stmt.goal

theorem successful_iff (stmt : Statement) : stmt.check = true ↔ Successful stmt := by
  rw [Statement.check]
  constructor
  · intro ok
    cases run : execute stmt.setup {} stmt.slots with
    | none => rw [run] at ok; cases ok
    | some s =>
      rw [run] at ok
      obtain ⟨bound,test⟩ := (Bool.and_eq_true _ _).mp ok
      exact ⟨s,(execute_iff _ _ _ _).mp run,of_decide_eq_true bound,(observed_iff _ _ _).mp test⟩
  · rintro ⟨s,steps,bound,observed⟩
    rw [(execute_iff _ _ _ _).mpr steps]
    exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true bound,(observed_iff _ _ _).mpr observed⟩

def Completes (ss : List Statement) : Prop := ∃ stmt, ss = [stmt] ∧ Successful stmt

theorem completes_iff (ss : List Statement) : check ss = true ↔ Completes ss := by
  constructor
  · intro ok
    match ss with
    | [] | _ :: _ :: _ => cases ok
    | [stmt] => exact ⟨stmt,rfl,(successful_iff _).mp ok⟩
  · rintro ⟨stmt,rfl,passed⟩
    exact (successful_iff _).mpr passed

def Pass (strictMode : Bool) (effective : String) : Prop :=
  ∃ ts ss, LexedWith lexAll strictMode effective ts ∧ parse ts = some ss ∧ ss ≠ [] ∧ Completes ss

theorem pass {src header body : String} {ts : Source.Tokens}
    {ss : List Statement} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some ss)
    (nonempty : ss ≠ []) (ok : check ss = true) (strictMode : Bool) :
    Pass strictMode (script strictMode src) :=
  ⟨ts,ss,lexedWith lexAll bind comment tokens strictMode,parsed,nonempty,(completes_iff ss).mp ok⟩

end JsProof.Test262.SpreadScripts
