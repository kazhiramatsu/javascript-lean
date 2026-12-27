import Test262RegexpFlagRealmError

/-! The pinned assertion compares the thrown object's constructor
identity. Error names play no part in deciding whether it passes.
The program accepts any nonempty sequence of projected calls. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.RegexpFlagRealm
open Objects
open PrimitiveHome (key)

structure Trial where
  callee : Side
  receiver : Side
  expected : Side
  deriving Repr, Lean.ToExpr

def Trial.check (a : Trial) : Bool :=
  decide (a.callee ≠ a.receiver ∧ a.callee = a.expected)

structure Passed (p : Pair) (h : Heap Unit) (a : Trial) (t : Heap Unit) : Prop where
  expected : IntrinsicOwn.Reads h (address a.expected .global) (key "TypeError")
    (.object (address a.expected .typeError))
  active : owner (address a.callee .getter) = some a.callee
  raised : invoke p (address a.callee .getter) (.object (address a.receiver .proto)) =
    some .typeError
  caught : ∃ i, Built p h t i a.callee ∧ Constructor t i a.expected

theorem pass {a : Trial} (std : Standard p h) (ok : a.check = true) :
    ∃ t, Passed p h a t ∧ Standard p t := by
  obtain ⟨cross,same⟩ := of_decide_eq_true ok
  have new := built std a.callee
  refine ⟨_,⟨(lookup std a.expected).2.2.1,home _,mismatch p cross,_,new,?_⟩,new.retained⟩
  rw [← same]
  exact new.constructor

theorem exact_test (out : Passed p h a t) : a.check = true := by
  obtain ⟨i,creation,tested⟩ := out.caught
  refine decide_eq_true ⟨?_,unique creation.constructor tested⟩
  intro same
  have raised := out.raised
  rw [← same,local_call] at raised
  cases raised

inductive Runs (p : Pair) : Heap Unit → List Trial → Heap Unit → Prop
  | done : Runs p h [] h
  | next : Passed p h a t → Runs p t rest last → Runs p h (a :: rest) last

theorem run (std : Standard p h) (ok : xs.all Trial.check = true) :
    ∃ t, Runs p h xs t := by
  induction xs generalizing h with
  | nil => exact ⟨_,.done⟩
  | cons _ _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨_,first,saved⟩ := pass std ok.1
    obtain ⟨t,tail⟩ := ih saved ok.2
    exact ⟨t,.next first tail⟩

theorem exact_run (ok : Runs p h xs t) : xs.all Trial.check = true := by
  induction ok with
  | done => rfl
  | next first _ ih => rw [List.all_cons,exact_test first,ih]; rfl

structure Program where
  flags : Pair
  tests : List Trial
  deriving Repr, Lean.ToExpr

def check (p : Program) := !p.tests.isEmpty && p.tests.all Trial.check
def Verified (p : Program) := p.tests.isEmpty = false ∧
  ∃ h t, Ready p.flags h ∧ Runs p.flags h p.tests t

theorem verified (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨h,setup,std⟩ := ready p.flags
  obtain ⟨t,rest⟩ := run std ok.2
  exact ⟨ok.1,h,t,setup,rest⟩

theorem verified_iff : check p = true ↔ Verified p := by
  refine ⟨verified,?_⟩
  rintro ⟨nonempty,_,_,_,ok⟩
  rw [check,nonempty,exact_run ok]
  rfl

end JsProof.Test262.RegexpFlagRealm
