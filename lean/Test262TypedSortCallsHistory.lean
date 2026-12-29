import Test262TypedSortCallsFrame
import Test262CompoundNumbers
import Test262Reflexivity

/-!
Propagation of an abrupt completion stops all subsequent comparisons.
On the normal path each actual call pushes one pair. Every pushed
pair is visited in the same order by the source's dense forEach. A
zero-call trace gives a counterexample to the observation itself.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortCalls
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open ByteConversions (Column)
open TypedArrays.Order (Query Allowed)
open TypedArrays.Order.Abort (issue)
set_option exponentiation.threshold 4096
open TypedArrays.Order.Abort (run)

def event (i : Nat) := ArrayEnds.insert 0 i i [.object (pairId i)]

inductive Pushes : Nat → List Query → List (Nat × Query) → Prop where
  | endLog : Pushes i [] []
  | push : i < Arrays.maxLength →
      (event i).script = [.put 0 i (.object (pairId i)),.resize 0 (i+1)] →
      returnKey = some (.ofNat 0) →
      Pushes (i+1) qs history → Pushes i (q::qs) ((i,q)::history)

inductive VisitsLog (strict : Bool) (x y : Test) : List (Nat × Query) → Prop where
  | done : VisitsLog strict x y []
  | visit : Observed strict x y i q → VisitsLog strict x y history →
      VisitsLog strict x y ((i,q)::history)

def log (i : Nat) : List Query → List (Nat × Query)
  | [] => []
  | q::qs => (i,q)::log (i+1) qs

theorem length (i : Nat) (qs : List Query) : (log i qs).length = qs.length := by
  induction qs generalizing i with
  | nil => rfl
  | cons q qs ih => rw [log,List.length_cons,ih,List.length_cons]

theorem pushed {i : Nat} {qs} (bound : i+List.length qs ≤ Arrays.maxLength) :
    Pushes i qs (log i qs) := by
  induction qs generalizing i with
  | nil => exact .endLog
  | cons q qs ih =>
    have next : i+1+qs.length ≤ Arrays.maxLength := by rw [Nat.add_right_comm];exact bound
    have step := ArrayEnds.push 0 i [.object (pairId i)]
    exact .push (Nat.le_trans (Nat.le_add_right _ _) next) step callback_ties.2 (ih next)

theorem listed {v : V} {xs : Column}
    (here : v ∈ xs.map Objects.Value.primitive) :
    ∃ d ∈ xs, v = .primitive d := by
  induction xs with
  | nil => cases here
  | cons x xs ih =>
    cases here with
    | head => exact ⟨x,.head _,rfl⟩
    | tail _ h =>
      obtain ⟨y,hy,eq⟩ := ih h
      exact ⟨y,.tail _ hy,eq⟩

theorem matchedPair {t : Test} {xs : Column} {q : Query}
    (ok : ∀ d ∈ xs, t.accepts d = true)
    (left : q.1 ∈ xs.map Objects.Value.primitive) (right : q.2 ∈ xs.map Objects.Value.primitive) :
    t.Matches q := by
  obtain ⟨x,hx,ex⟩ := listed left
  obtain ⟨y,hy,ey⟩ := listed right
  exact Test.matched ⟨x,ex,ok _ hx⟩ ⟨y,ey,ok _ hy⟩

theorem visited {xs : Column} {x y qs}
    (ok : Mode.verify xs (.save x y) = true) (valid : Allowed xs qs) (strict : Bool) (i : Nat) :
    VisitsLog strict x y (log i qs) := by
  rw [Mode.verify,Values.checked_all] at ok
  induction qs generalizing i with
  | nil => exact .done
  | cons q qs ih =>
    obtain ⟨left,right⟩ := valid q (.head _)
    have each := fun d h => Bool.and_eq_true_iff.mp (ok d h)
    exact .visit (observed strict i
      (matchedPair (fun d h => (each d h).1) left right)
      (matchedPair (fun d h => (each d h).2) left right))
      (ih (fun r h => valid r (.tail _ h)) _)

def nonzero (qs : List Query) :=
  (Number.ofNat 0).lt (.ofNat (log 0 qs).length)

theorem positive {qs : List Query} (ok : qs ≠ []) (limit : qs.length ≤ Arrays.maxLength) :
    nonzero qs = true := by
  rw [nonzero,length,Number.natural_lt (by decide) (Nat.le_trans limit (by decide))]
  apply decide_eq_true
  cases qs with
  | nil => exact False.elim (ok rfl)
  | cons => exact Nat.succ_pos _

def Checked (mode : Mode) (strict : Bool) (qs : List Query) : Prop :=
  match mode with
  | .save x y =>
    Pushes 0 qs (log 0 qs) ∧ nonzero qs = true ∧ VisitsLog strict x y (log 0 qs)
  | .stop n =>
    Test262.Compound.ArithmeticNumber.sum (.ofNat 0) (.ofNat 1) = some (.ofNat 1) ∧
    ∃ q rest, qs = q::rest ∧ run 1 0 qs = ⟨n,[issue q],.testError⟩

theorem increment : Test262.Compound.ArithmeticNumber.sum (.ofNat 0) (.ofNat 1) =
    some (.ofNat 1) := by kernel_rfl

theorem checks {m : Mode} {xs qs} (valid : Allowed xs qs)
    (ok : m.verify xs = true) (cond : m.requirement qs) (strict : Bool) :
    Checked m strict qs := by
  cases m with
  | stop n =>
    have count : n = 1 := of_decide_eq_true ok
    subst n
    cases qs with
    | nil => exact False.elim (cond rfl)
    | cons q qs => exact ⟨increment,q,qs,rfl,rfl⟩
  | save x y =>
    obtain ⟨existsCall,limit⟩ := cond
    exact ⟨pushed (by rw [Nat.zero_add];exact limit),positive existsCall limit,visited ok valid strict 0⟩

theorem fails_empty (m : Mode) (strict : Bool) : ¬ Checked m strict [] := by
  cases m with
  | save => intro h;cases h.2.1
  | stop =>
    intro h
    obtain ⟨_,_,bad,_⟩ := h.2
    cases bad
end JsProof.Test262.TypedSortCalls
