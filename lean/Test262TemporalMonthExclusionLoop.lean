import Test262TemporalMonthExclusionScope

/-!
Every iteration writes the increment, including the continue
branch at five. Only the other indices evaluate the interpolation
and allocate a RangeError. The terminal global value is thirteen.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthExclusion
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil MonthBound
open TemporalMonthBound (Mode excluded LiteralObject OptionsObject)
open TemporalInvalid (Realm Site Live)
open TemporalLunarDelta (numeric)
open GeneratorMeta (ascii key)
open Objects.Intl
open TopLevel (Env)
open TemporalChain (Vars Write Declare)

variable {S : Type} {w t : World S} {r : Realm} {p : Program} {f : Family}
variable {x : Request} {inside : Bool} {i : Nat}

inductive Branch (strict : Bool) (r : Realm) (p : Program) (i : Nat) : World S → World S → Prop where
  | skip {w : World S} : i = 5 → Branch strict r p i w w
  | enter {w u : World S} : i ≠ 5 → generated i = ascii (call p i).code.text →
    Threw strict r p.family true (call p i) w u → Branch strict r p i w u

inductive Iterations (strict : Bool) (r : Realm) (p : Program) :
    World S → Env → Nat → World S → Env → Prop where
  | done {w : World S} {e : Env} :
    Cell strict e 13 → Number.le (.ofNat 13) (.ofNat 12) = false →
    Iterations strict r p w e 13 w e
  | more {w u t : World S} {e g z : Env} {i} : Cell strict e i → Counter i →
    Branch strict r p i w u → Write strict e index (number (i+1)) g →
    Iterations strict r p u g (i+1) t z → Iterations strict r p w e i t z

theorem branch (strict : Bool) (live : Live r (site p.family) w) (step : Counter i)
    (ok : decide (i = 5) || test p.family true (call p i)) :
    ∃ u, Branch strict r p i w u ∧ w.extendsHeap u := by
  by_cases skip : i = 5
  · exact ⟨w,.skip skip,World.unchanged w⟩
  · rw [decide_eq_false skip,Bool.false_or] at ok
    obtain ⟨u,threw,e⟩ := rejects strict live ok
    exact ⟨u,.enter skip step.interpolated threw,e⟩

theorem iterate {count : Nat} {e : Env} (strict : Bool) (live : Live r (site p.family) w)
    (cell : Cell strict e i) (pos : 0 < i) (total : i+count = 13)
    (ok : checkFrom p count i) :
    ∃ t z, Iterations strict r p w e i t z ∧ w.extendsHeap t ∧ Cell strict z 13 := by
  induction count generalizing w e i with
  | zero =>
    rw [Nat.add_zero] at total
    subst i
    exact ⟨w,e,.done cell done,World.unchanged w,cell⟩
  | succ count ih =>
    rw [Nat.add_succ] at total
    have rest : i+count = 12 := Nat.succ.inj total
    have step := counter pos (Nat.le_trans (Nat.le_add_right i count) (Nat.le_of_eq rest))
    rw [checkFrom,Bool.and_eq_true] at ok
    obtain ⟨u,b,h⟩ := branch strict live step ok.1
    obtain ⟨g,write,after⟩ := advance cell
    obtain ⟨t,z,tail,kept,last⟩ := ih (live.preserved h) after (Nat.zero_lt_succ _)
      (by rw [Nat.succ_add]; exact total) ok.2
    exact ⟨t,z,.more cell step b write tail,World.append h kept,last⟩

end JsProof.Test262.TemporalMonthExclusion
