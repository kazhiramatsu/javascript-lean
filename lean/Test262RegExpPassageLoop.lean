import Test262RegExpPassageSetup

/-! ECMA-262 (2025) §§13.4.2, 14.7.2, 22.2.6.2. The do-while
body runs once even on a failed first match. Only a non-null
object advances the counter. Break skips the condition. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpPassage
open Objects
open Values (Text Number)
open TopLevel (Env)
open RegExpCore (Code Hit array)
open Objects.RegExpPassage (Trace)
open RegExpSweep (Live Increment Read text)
open RegExpSteps (ops)
open StringScripts (World)

structure Inputs (a : Vars) (s : Text) (i : ObjectId) (e : Env) : Prop where
  receiver : Read e a.x.r (.object i)
  subject : Read e a.x.s (text s)

inductive Loop (a : Vars) (p : Code) (s : Text) (i : ObjectId) :
    World → Env → Nat → Nat → Nat → World → Env → Prop
  | exit : Inputs a s i e → Live h i n → Called p i s h none t →
      RegExpCore.Written ops i 0 h (.normal true,t) →
      Store a e (.primitive .null) f → Loop a p s i h e n k 0 t f
  | next {hit : Hit} : Inputs a s i e → Live h i n →
      Called p i s h (some j) u →
      RegExpCore.Written ops i hit.stop.index h (.normal true,t) →
      t.node j = none → u.node j = some (array ops.arrayPrototype s p.captures hit) →
      RegExpCore.Entries (array ops.arrayPrototype s p.captures hit) s p.captures hit →
      Store a e (.object j) f → Objects.Value.object j ≠ .primitive .null →
      Increment a.x f g k → (Number.ofNat 1).truth = true →
      Loop a p s i u g hit.stop.index (k+1) remaining w z →
      Loop a p s i h e n k (remaining+1) w z

variable {a : Vars} {p : Code} {s : Text} {i k n count target : Nat}
    {e : Env} {h : World} {v : Objects.Value}

theorem loop (good : Eligible p) (valid : Strings.allowed s = true) (trace : Trace p s n count)
    (enough : k + count ≤ 2^53) (live : Live h i n) (start : Cells a s i target k e v) :
    ∃ t f, Loop a p s i h e n k count t f ∧ Live t i 0 ∧
      Cells a s i target (k+count) f (.primitive .null) := by
  induction trace generalizing h k e v with
  | done no =>
    obtain ⟨t,call,reset,ready⟩ := failure good valid live no
    obtain ⟨f,store,vars⟩ := start.store (.primitive .null)
    exact ⟨t,f,.exit ⟨start.regs.receiver.read,start.regs.input.read⟩ live call reset store,ready,vars⟩
  | next first _ _ _ ih =>
    obtain ⟨j,t,u,call,ready,written,fresh,slot,entries⟩ := success good valid live first
    obtain ⟨f,store,saved⟩ := start.store (.object j)
    rw [← Nat.add_assoc _ _ 1,Nat.add_right_comm] at enough
    obtain ⟨g,inc,vars⟩ := saved.next (Nat.le_trans (Nat.le_add_right _ _) enough)
    obtain ⟨w,z,more,fin,bindings⟩ := ih enough ready vars
    refine ⟨w,z,.next ⟨start.regs.receiver.read,start.regs.input.read⟩ live call written fresh slot
      entries store (by intro eq;cases eq) inc (Number.natural_truth 1) more,fin,?_⟩
    rw [← Nat.add_assoc _ _ 1,Nat.add_right_comm]
    exact bindings

end JsProof.Test262.RegExpPassage
