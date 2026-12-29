import Test262DescriptorFlow

/-! Fresh symbols used by the Script are distinct from intrinsic
symbols. The in operator searches the entire ordinary prototype
chain without getting the value, even for an accessor. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorSymbol
open Objects
open DescriptorScripts (Store Statement Modes ordinary guard_then)
open Objects.Assign (bind_some_iff)

inductive Command where
  | plain (stmt : Statement)
  | has (key target : String) (expected : Bool)
  deriving Repr, Lean.ToExpr

abbrev Program := List Command

def reserve (s : Store) : Command → Store
  | .plain a => DescriptorScripts.declared s a
  | .has .. => s

def start (p : Program) := p.foldl reserve DescriptorScripts.fresh

def membership (h : Store) (key target : String) (expected : Bool) : Option Store := do
  let .symbol k ← DescriptorScripts.lookup h key | none
  let .object i ← DescriptorScripts.lookup h target | none
  guard (decide (k ≠ 0) && ordinary h i)
  let entry ← search h i (.symbol k) h.nodes.length
  guard (decide (entry.isSome = expected))
  return h

def Has (h : Store) (key target : String) (expected : Bool) :=
  ∃ k i entry,
    DescriptorScripts.lookup h key = some (.symbol k) ∧ DescriptorScripts.lookup h target = some (.object i) ∧
    k ≠ 0 ∧ ordinary h i = true ∧
    Search h i (.symbol k) h.nodes.length entry ∧ entry.isSome = expected

theorem membership_iff {h key target expected t} :
    membership h key target expected = some t ↔ Has h key target expected ∧ t = h := by
  unfold membership
  constructor
  · intro ok
    obtain ⟨v,keyRef,ok⟩ := bind_some_iff.mp ok
    cases v with
    | primitive _ | object _ => cases ok
    | symbol k =>
      obtain ⟨o,objRef,ok⟩ := bind_some_iff.mp ok
      cases o with
      | primitive _ | symbol _ => cases ok
      | object i =>
        obtain ⟨valid,ok⟩ := guard_then.mp ok
        obtain ⟨entry,seen,ok⟩ := bind_some_iff.mp ok
        obtain ⟨test,last⟩ := guard_then.mp ok
        obtain ⟨fresh,plain⟩ := Bool.and_eq_true_iff.mp valid
        exact ⟨⟨k,i,entry,keyRef,objRef,of_decide_eq_true fresh,plain,
          search_iff.mpr seen,of_decide_eq_true test⟩,(Option.some.inj last).symm⟩
  · rintro ⟨⟨k,i,entry,keyRef,objRef,fresh,plain,seen,test⟩,rfl⟩
    exact bind_some_iff.mpr ⟨_,keyRef,bind_some_iff.mpr ⟨_,objRef,
      guard_then.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true fresh,plain⟩,
        bind_some_iff.mpr ⟨_,search_iff.mp seen,guard_then.mpr ⟨decide_eq_true test,rfl⟩⟩⟩⟩⟩

def step (strict : Bool) (h : Store) : Command → Option Store
  | .plain a => DescriptorScripts.step strict true h a
  | .has key target expected => membership h key target expected

def Step (strict : Bool) (h : Store) (a : Command) (t : Store) : Prop :=
  match a with
  | .plain stmt => DescriptorScripts.Acts strict true h stmt t
  | .has key target expected => Has h key target expected ∧ t = h

theorem step_iff {strict h a t} : step strict h a = some t ↔ Step strict h a t := by
  cases a with
  | plain => exact DescriptorScripts.step_iff
  | has => exact membership_iff

def run (strict : Bool) : Store → Program → Option Store
  | h,[] => some h
  | h,a::as => do run strict (← step strict h a) as

inductive Executes (strict : Bool) : Store → Program → Store → Prop where
  | nil : Executes strict h [] h
  | cons : Step strict h a t → Executes strict t as u → Executes strict h (a::as) u

theorem run_iff {strict h p u} :
    run strict h p = some u ↔ Executes strict h p u := by
  induction p generalizing h with
  | nil =>
    constructor
    · intro ok;cases ok;exact .nil
    · intro ok;cases ok;rfl
  | cons a as ih =>
    rw [run]
    constructor
    · intro ok
      obtain ⟨t,first,rest⟩ := bind_some_iff.mp ok
      exact .cons (step_iff.mp first) (ih.mp rest)
    · intro ok
      cases ok with
      | cons done more => exact bind_some_iff.mpr ⟨_,step_iff.mpr done,ih.mpr more⟩

def check (m : Modes) (p : Program) :=
  (!m.includes false || (run false (start p) p).isSome) &&
    (!m.includes true || (run true (start p) p).isSome)

def Verified (strict : Bool) (p : Program) := ∃ t, Executes strict (start p) p t

theorem verified {m p} (ok : check m p = true) (strict : Bool) (required : m.includes strict = true) :
    Verified strict p := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  have valid : (run strict (start p) p).isSome = true := by
    cases strict
    · rw [required] at a;exact a
    · rw [required] at b;exact b
  cases done : run strict (start p) p with
  | some t => exact ⟨t,run_iff.mp done⟩
  | none => rw [done] at valid;cases valid

end JsProof.Test262.DescriptorSymbol
