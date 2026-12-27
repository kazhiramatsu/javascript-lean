import Test262StringGateOrigins

/-! The second invocation receives an empty evaluated argument list.
Missing [[Call]] and missing [[Construct]] are checked separately.
Both TypeErrors reach the native-error arm of the local catch. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringGate
open Objects
open StringCreation (initial boxes)

theorem evaluate_iff : evaluate x = some r ↔ Produced x r := by
  refine ⟨produced,?_⟩
  intro ok
  cases ok with
  | intrinsic => rfl
  | direct ran => rw [evaluate,StringCreation.invoke_iff.mpr ran];rfl
  | constructed ran diff slot =>
    rw [evaluate,StringCreation.invoke_iff.mpr ran]
    exact wrapped_iff.mpr ⟨diff,slot,rfl⟩
  | coerced ran diff slot =>
    rw [evaluate,Boxing.run_iff.mpr ran]
    exact wrapped_iff.mpr ⟨diff,slot,rfl⟩

inductive Callable : Kind → Prop where
  | string : Callable .function

inductive Constructible : Kind → Prop where
  | string : Constructible .function

inductive Form where
  | call | construct
  deriving Lean.ToExpr

def supported : Form → Kind → Bool
  | .call,.function | .construct,.function => true
  | _,_ => false

theorem callable_iff : supported .call k = true ↔ Callable k := by
  cases k
  · exact ⟨fun _ => .string,fun _ => rfl⟩
  all_goals exact ⟨fun bad => (by cases bad),fun bad => (by cases bad)⟩

theorem constructible_iff : supported .construct k = true ↔ Constructible k := by
  cases k
  · exact ⟨fun _ => .string,fun _ => rfl⟩
  all_goals exact ⟨fun bad => (by cases bad),fun bad => (by cases bad)⟩

inductive Rejects : Form → Kind → Prop where
  | call : ¬Callable k → Rejects .call k
  | construct : ¬Constructible k → Rejects .construct k

theorem rejects_iff : supported f k = false ↔ Rejects f k := by
  rw [Bool.eq_false_iff,Ne]
  cases f with
  | call =>
    rw [callable_iff]
    exact ⟨Rejects.call,fun r => by cases r;assumption⟩
  | construct =>
    rw [constructible_iff]
    exact ⟨Rejects.construct,fun r => by cases r;assumption⟩

theorem both (made : Produced x r) (nonfunction : x ≠ .intrinsic) :
    Rejects .call r.role ∧ Rejects .construct r.role := by
  cases made with
  | intrinsic => exact False.elim (nonfunction rfl)
  | direct | constructed | coerced => exact ⟨rejects_iff.mp rfl,rejects_iff.mp rfl⟩

theorem wrapper (ok : Boxing.Boxable (.primitive (.text s))) :
    ∃ i t, Produced (.object s) ⟨.wrapper,.object i,t⟩ ∧ initial.node i = none ∧
      StringScripts.unbox t 14 i = some (.primitive (.text s)) := by
  obtain ⟨_,i,t,_,ran,created,saved⟩ := Boxing.wrapped boxes initial ok (mode:=.construct) trivial
  have fresh : i ≠ 35 := by rw [created.id];exact (by decide : 37 ≠ 35)
  have read : StringScripts.unbox t 14 i = some (.primitive (.text s)) := by
    change t.extra = StringCreation.remember initial.extra i (.primitive (.text s)) at saved
    rw [StringScripts.unbox,saved,StringCreation.remembers];rfl
  refine ⟨i,t,.coerced (Boxing.run_iff.mp ran) fresh ?_,created.fresh,read⟩
  rw [StringMutation.stringSlot,read]

structure Program where
  target : Origin
  attempt : Form
  deriving Lean.ToExpr

def Verified (p : Program) :=
  ∃ r, Produced p.target r ∧ Rejects p.attempt r.role ∧ MethodFacts.Instance 4 2 true

def check (p : Program) :=
  match evaluate p.target with
  | none => false
  | some r => !(supported p.attempt r.role)

theorem check_iff : check p = true ↔ Verified p := by
  constructor
  · intro ok
    rw [check] at ok
    cases ran : evaluate p.target with
    | none => rw [ran] at ok;cases ok
    | some r =>
      rw [ran] at ok
      exact ⟨r,produced ran,rejects_iff.mp (Bool.not_eq_true' .. |>.mp ok),
        MethodFacts.native_instance⟩
  · rintro ⟨r,ran,no,_⟩
    rw [check,evaluate_iff.mpr ran]
    change !(supported p.attempt r.role) = true
    rw [rejects_iff.mpr no];rfl

theorem verified (ok : check p = true) : Verified p := check_iff.mp ok

end JsProof.Test262.StringGate
