import Test262DateSetterEffectsPost

/-! Whole-script composition through the same heap. Projection onto the
two local counters is exact. The result binding receives NaN in every
row and is overwritten before it could be used as an input. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.DateSetterEffects
open Objects Objects.Dates
open Values (Number)
open GeneratorMeta (key V)
open AnnexDate (table Ready)
open DateRealm (Holds)
set_option exponentiation.threshold 4096

structure Row where
  bad : Bool
  setter : Setter
  args : List Input
  first : Nat
  second : Option Nat
  deriving Lean.ToExpr

def matchesSecond (x : Nat) : Option Nat → Bool
  | none => true
  | some y => decide (x = y)

def matchesRead (r : Registers) (row : Row) :=
  decide (r.first = row.first) && matchesSecond r.second row.second

def validRow (row : Row) := decide (0 < row.args.length ∧ row.args.length ≤ row.setter.arity)

def accepted (r : Registers) : List Row → Bool
  | [] => true
  | row::rows =>
    let out := effects r row.args
    (validRow row && matchesRead out row) && accepted out rows

def Counts (r : Registers) (row : Row) :=
  Harness.Returns (some true) (.number (.ofNat r.first)) (.number (.ofNat row.first)) ∧
  ∀ n, row.second = some n →
    Harness.Returns (some true) (.number (.ofNat r.second)) (.number (.ofNat n))

theorem comparison {n m : Nat} (eq : n = m) :
    Harness.Returns (some true) (.number (.ofNat n)) (.number (.ofNat m)) := by
  subst m
  exact .sameValue ((Harness.same_iff _ _).mpr rfl)

theorem counted {r row} (ok : matchesRead r row = true) : Counts r row := by
  obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨comparison (of_decide_eq_true first),?_⟩
  intro n found
  rw [found,matchesSecond] at second
  exact comparison (of_decide_eq_true second)

inductive History : W → List Row → W → Prop where
  | done : History w [] w
  | next {row : Row} {u : W} : Transition w row.bad row.setter row.args u →
      Counts u.heap.extra row → History u rows t → History w (row::rows) t

def writes : List Row → List Assignment
  | [] => []
  | row :: more => events row.args ++ writes more

theorem history {w rows} (live : Active w) (ok : accepted w.heap.extra rows = true) :
    ∃ t, History w rows t ∧ Active t ∧ Preserve w t ∧
      t.heap.extra.trace = (writes rows).reverse ++ w.heap.extra.trace := by
  induction rows generalizing w with
  | nil => exact ⟨w,.done,live,fun _ _ h => ⟨h,rfl⟩,rfl⟩
  | cons row rows ih =>
    obtain ⟨both,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨size,see⟩ := Bool.and_eq_true_iff.mp both
    have len : 0 < row.args.length ∧ row.args.length ≤ row.setter.arity := of_decide_eq_true size
    obtain ⟨u,step⟩ := transition live row.bad len.1 len.2
    rw [← step.registers] at see rest
    obtain ⟨t,later,active,pres,log⟩ := ih step.active rest
    refine ⟨t,.next step (counted see) later,active,step.frame.trans pres,?_⟩
    rw [log,step.log,writes,List.reverse_append,List.append_assoc]

abbrev Program := List Row

def beginning : Registers := ⟨0,0,[]⟩
def initial := AnnexDate.initial beginning
def check (p : Program) := accepted beginning p

def Verified (p : Program) := ∃ t, History initial p t ∧ Active t ∧
    Preserve initial t ∧ t.heap.extra.trace = (writes p).reverse

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  obtain ⟨t,seq,live,frame,log⟩ := history (active beginning) (rows:=p) ok
  refine ⟨t,seq,live,frame,?_⟩
  exact log.trans (List.append_nil _)

end JsProof.Test262.DateSetterEffects
