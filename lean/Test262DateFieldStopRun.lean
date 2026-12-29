import Test262DateFieldStopSetup

/-! All catches observe distinct freshly allocated errors in one realm.
The function does not allocate a Date receiver upon abrupt completion.
The counter remains zero even after earlier errors have been caught. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateFieldStop
open Objects Objects.Dates
open GeneratorMeta (V)
open DateFailure (Caught exception raised)

structure Row where
  constructorCall : Bool
  numbers : List Epoch
  following : Bool
  expectsHarness : Bool
  expectedCount : Option Nat
  deriving Repr, Lean.ToExpr

abbrev Program := List Row

def suffix (r : Row) : List V := if r.following then [.object 15] else []
def args (r : Row) := r.numbers.map Epoch.value ++ .object 13 :: suffix r

def scope (r : Row) := decide ((args r).length ≤ 7) &&
  (!r.constructorCall || decide (2 ≤ (args r).length))

def Row.ok (r : Row) :=
  scope r && r.numbers.all Epoch.safe && r.expectsHarness && decide (r.expectedCount.getD 0 = 0)

def check (p : Program) := decide (p.isEmpty = false) && p.all Row.ok

structure Stop (w : State) (r : Row) (t : State) : Prop where
  called : DateFieldRealm.Called w r.constructorCall
  range : scope r = true
  fromThrower : Invoked 13 14 fail w (.throwValue (exception w)) t
  result : ∀ later, Converts (convert later) (args r) w (.throwValue (exception w)) t
  error : Caught harness w t (exception w)
  observed : r.expectsHarness = true
  unchanged : t.heap.extra = w.heap.extra
  counter : r.expectedCount.getD 0 = t.heap.extra

theorem stopped {w r} (pre : Ready w) (ok : Row.ok r = true) :
    Stop w r (raised harness w) ∧ Ready (raised harness w) ∧ w.extendsHeap (raised harness w) := by
  obtain ⟨ok,n⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ok,err⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨size,safe⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨caught,ext,post⟩ := caught pre
  exact ⟨⟨pre.global.call _,size,aborts pre,fun later =>
    (prior later w safe).thenThrow (failed pre later) (suffix r),caught,err,ext.1,
    (of_decide_eq_true n).trans post.empty.symm⟩,post,ext⟩

inductive Sequence : State → Program → State → Prop where
  | done : Sequence w [] w
  | more : Stop w r t → Sequence t rs u → Sequence w (r::rs) u

theorem sequence {w rs} (pre : Ready w) (ok : List.all rs Row.ok = true) :
    ∃ t, Sequence w rs t ∧ Ready t ∧ w.extendsHeap t := by
  induction rs generalizing w with
  | nil => exact ⟨_,.done,pre,World.refl _⟩
  | cons r rs ih =>
    rw [List.all_cons] at ok
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨stop,post,old⟩ := stopped pre head
    obtain ⟨t,more,after,ext⟩ := ih post tail
    exact ⟨t,.more stop more,after,World.append old ext⟩

def Verified (p : Program) :=
  p.isEmpty = false ∧ Ready initial ∧ ∃ t, Sequence initial p t ∧ Ready t ∧ initial.extendsHeap t

theorem verified {p} (ok : check p = true) : Verified p := by
  obtain ⟨used,all⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨of_decide_eq_true used,ready,sequence ready all⟩

end JsProof.Test262.DateFieldStop
