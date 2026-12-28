import Test262RegExpPassageLoop
import Test262RegExpPassageStrings

/-! The semantic conclusion mentions the evaluated expression
and Script state. Only the replay certificate uses segmentation.
A target from the assertion cannot steer the search. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpPassage
open Objects
open Values (Text Number)
open RegExpSweep (Live Read num)
open RegExpModifier (initial)
open Objects.RegExpPassage (Flow Trace Marker join compute checked full)

structure Script where
  vars : Vars
  literal : RegExpSetSite.Literal
  pattern : RegExpCore.Code
  target : Nat
  deriving Lean.ToExpr

structure Program where
  script : Script
  words : Words
  deriving Lean.ToExpr

def Verified (p : Program) :=
  let a := p.script
  ∃ s i u e n t f, Evaluated initial.heap p.words s ∧
    RegExpSetSite.Entered language initial a.literal a.pattern i u ∧
    Setup a.vars s i a.target e ∧ Trace a.pattern s 0 n ∧
    Loop a.vars a.pattern s i u.heap e 0 0 n t f ∧ Live t i 0 ∧
    Cells a.vars s i a.target n f (.primitive .null) ∧
    Read f a.vars.x.k (num n) ∧ Read f a.vars.y (num a.target) ∧
    n ≤ s.length ∧ (Number.ofNat n).sameValue (.ofNat a.target) = true ∧ n = a.target

def enabled (a : Script) := fresh a.vars && ready a.literal a.pattern

def check (p : Program) :=
  enabled p.script && !(terms p.words).isEmpty &&
  match compute p.script.pattern {} (blocks p.words) with
  | some t => decide (t.hits = p.script.target)
  | none => false

theorem complete {a : Script} {t : Marker} (init : enabled a = true)
    (nonempty : (terms xs).isEmpty = false) (flow : Flow a.pattern {} (blocks xs) t)
    (compare : t.hits = a.target) : Verified ⟨a,xs⟩ := by
  obtain ⟨declarations,pattern⟩ := Bool.and_eq_true_iff.mp init
  obtain ⟨good,i,u,entered,live⟩ := allocated pattern
  obtain ⟨valid,bounded,trace⟩ := full good.global good.free flow
  let s := join (blocks xs)
  obtain ⟨e,setup⟩ := setup declarations s i a.target
  obtain ⟨d,g,l,w,hoist,subject,want,receiver,counter,regs⟩ := setup
  have small : 0 + t.hits ≤ 2^53 := by
    rw [Nat.zero_add]
    exact Nat.le_trans bounded (Nat.le_trans (Strings.allowed_iff.mp valid).2 (by decide))
  obtain ⟨h,f,ran,endAt,observed⟩ := loop good valid trace small live regs
  rw [Nat.zero_add] at observed
  exact ⟨s,i,u,e,t.hits,h,f,evaluated _ nonempty valid,entered,
    ⟨d,g,l,w,hoist,subject,want,receiver,counter,regs⟩,trace,ran,endAt,observed,
    observed.regs.count.read,observed.expected.read,bounded,
    (Number.sameValue_iff _ _).mpr (congrArg Number.ofNat compare),compare⟩

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨ready,run⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨init,has⟩ := Bool.and_eq_true_iff.mp ready
  split at run
  next t hit => exact complete init (Bool.not_eq_true' _ |>.mp has) (checked hit) (of_decide_eq_true run)
  next => cases run

end JsProof.Test262.RegExpPassage
