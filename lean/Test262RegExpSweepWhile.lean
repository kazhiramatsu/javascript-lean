import Test262RegExpSweepEnv

/-! Repeatedly resolve the receiver and input. Only the successful
branch increments the Script variable. The explicit natural count is
exact at every assignment and the final length assertion. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSweep
open Objects
open Values (Text Number)
open Objects.RegExpSweep (Trace sweep count complete bounded)
open StringScripts (World getter)
open TopLevel (Env)
open RegExpCore (Class Hit)
open RegExpContext (Invoked)
open RegExpSteps (ops)

inductive Loop (x : Names) (s : Text) (i : ObjectId) (c : Class) :
    World → Env → Nat → Nat → List Hit → World → Env → Prop
  | exit : Registers x s i k e → Live h i n →
      Invoked (literal c true).rule i .exec (.text s) h (.normal none,t) →
      RegExpCore.Written ops i 0 h (.normal true,t) →
      Loop x s i c h e n k [] t e
  | next {a : Hit} : Registers x s i k e → Live h i n →
      Invoked (literal c true).rule i .exec (.text s) h (.normal (some j),u) →
      RegExpCore.Written ops i a.stop.index h (.normal true,t) →
      t.node j = none → u.node j = some (RegExpCore.array ops.arrayPrototype s 0 a) →
      Increment x e f k →
      Loop x s i c u f a.stop.index (k+1) tail w z →
      Loop x s i c h e n k (a::tail) w z

theorem Loop.keep (ok : Loop x s i c h e n k xs t z) (old : Bound e name v)
    (ne : name ≠ x.k) : Bound z name v := by
  induction ok with
  | exit => exact old
  | next reg _ _ _ _ _ changeCount _ ih =>
    have eq := Option.some.inj ((changeCount.assigned false).symm.trans
      ((reg.count.write _).1 false))
    exact ih (eq.symm ▸ old.keep ne _)

theorem loop (valid : Strings.allowed s = true) (trace : Trace c s n xs)
    (enough : k + xs.length ≤ 2^53) (live : Live h i n) (start : Registers x s i k e) :
    ∃ t z, Loop x s i c h e n k xs t z ∧ Live t i 0 ∧ Registers x s i (k+xs.length) z := by
  induction trace generalizing h k e with
  | done no =>
    obtain ⟨t,call,reset,ready⟩ := failure live valid no
    exact ⟨t,e,.exit start live call reset,ready,start⟩
  | @next n a tail first _ _ _ ih =>
    obtain ⟨j,t,u,call,ready,written,fresh,slot,_⟩ := success live valid first
    rw [List.length_cons,← Nat.add_assoc _ _ 1,Nat.add_right_comm] at enough
    obtain ⟨inc,regs⟩ := start.increment (Nat.le_trans (Nat.le_add_right _ _) enough)
    obtain ⟨w,z,more,fin,bindings⟩ := ih enough ready regs
    refine ⟨w,z,.next start live call written fresh slot inc more,fin,?_⟩
    rw [List.length_cons,← Nat.add_assoc _ _ 1,Nat.add_right_comm]
    exact bindings

structure Counted (x : Names) (s : Text) (i : Nat) (c : Class) (h : World) (e : Env)
    (t : World) (z : Env) : Prop where
  search : Trace c s 0 (sweep c 0 s)
  calls : Loop x s i c h e 0 0 (sweep c 0 s) t z
  final : Live t i 0
  vars : Registers x s i (count c s) z

theorem counted (c : Class) (valid : Strings.allowed s = true) (live : Live h i 0)
    (start : Registers x s i 0 e) : ∃ t z, Counted x s i c h e t z := by
  have size := (Strings.allowed_iff.mp valid).2
  obtain ⟨path,exactSize⟩ := complete c size
  have bound : 0 + (sweep c 0 s).length ≤ 2^53 := by
    rw [Nat.zero_add,exactSize]
    exact Nat.le_trans (bounded c s) (Nat.le_trans size (by decide))
  obtain ⟨t,z,steps,last,endVars⟩ := loop valid path bound live start
  rw [Nat.zero_add,exactSize] at endVars
  exact ⟨t,z,path,steps,last,endVars⟩

theorem Counted.same_iff (ok : Counted x s i c h e t z) (valid : Strings.allowed s = true) :
    Read z x.s (text s) ∧ Read z x.k (num (count c s)) ∧
    ((Number.ofNat s.length).sameValue (.ofNat (count c s)) = true ↔
      ∀ u ∈ s, c.accepts false u = true) := by
  have small : s.length ≤ 2^53 := Nat.le_trans (Strings.allowed_iff.mp valid).2 (by decide)
  refine ⟨ok.vars.input.read,ok.vars.count.read,?_⟩
  rw [Number.sameValue_iff,← Objects.RegExpSweep.total]
  exact ⟨fun eq => Number.natural_injective (Nat.le_trans (bounded _ _) small) small eq.symm,
    fun eq => congrArg _ eq.symm⟩

end JsProof.Test262.RegExpSweep
