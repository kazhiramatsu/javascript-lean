import Test262SmIterationGcHistory

/-!
The two for loops generate direct next and send traces. The nested throw loop generates a fresh history for every proper prefix, always followed by the done check. Theorems apply to all lengths and arbitrary split positions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmIterationGc
open Objects
open Values (Text Number Datum)
open GeneratorMeta (V Store key num str flag ascii unpack repack)
open GeneratorControl (Flow Trace drive Exit injected)
open YieldDelegate (Request)

def finalNext : Check := ⟨.next .undef,.result .undef true⟩
def insertThrow : Check := ⟨.raise 6,.throws 1⟩

def normal (sent : V) : List V → History
  | [] => [finalNext]
  | x::xs => ⟨.next sent,.result x xs.isEmpty⟩ :: normal sent xs

-- The proper prefix excludes the expected terminal result. At the
-- index where a throw is injected, even the zero-length prefix has
-- its own fresh iterator.
def faults (prev : History) : List V → List History
  | [] => []
  | v::vs => (prev ++ [insertThrow,finalNext]) ::
      faults (prev ++ [⟨.next .undef,.result v false⟩]) vs

def previous : List V → History
  | [] => []
  | v::vs => ⟨.next .undef,.result v false⟩ :: previous vs

theorem each_fault (prev : History) (xs : List V) (v : V) (ys : List V) :
    ((prev ++ previous xs) ++ [insertThrow,finalNext]) ∈ faults prev (xs ++ v::ys) := by
  induction xs generalizing prev with
  | nil => rw [previous,List.append_nil,List.nil_append,faults];exact .head _
  | cons w xs ih =>
    rw [previous,List.cons_append,faults]
    refine .tail _ ?_
    have ok := ih (prev ++ [⟨.next .undef,.result w false⟩])
    rw [List.append_assoc prev _ (previous xs)] at ok
    exact ok

theorem fault_count (prev : History) (xs : List V) :
    (faults prev xs).length = xs.length := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih => rw [faults,List.length_cons,List.length_cons,ih]

structure Samples where
  plain : List V
  sent : V
  replies : List V
  deriving Repr, Lean.ToExpr

def Samples.plan (s : Samples) :=
  normal .undef s.plain :: normal s.sent s.replies :: faults [] s.plain

theorem trial_count (s : Samples) : s.plan.length = s.plain.length + 2 := by
  rw [Samples.plan,List.length_cons,List.length_cons,fault_count]

def repeatRuns (b : Body) : List History → Option Nat
  | [] => some 0
  | a::as => do
    let n ← run b a
    let m ← repeatRuns b as
    pure (n+m)

inductive Series (b : Body) : List History → Nat → Prop where
  | nil : Series b [] 0
  | cons : Both b history n → Series b hs m → Series b (history::hs) (n+m)

theorem series_iff : repeatRuns b hs = some total ↔ Series b hs total := by
  constructor
  · intro ready
    induction hs generalizing total with
    | nil => cases ready;exact .nil
    | cons a as ih =>
      rw [repeatRuns] at ready
      obtain ⟨_,r,rest⟩ := unpack ready
      obtain ⟨_,rs,h⟩ := unpack rest
      cases h
      exact .cons (run_iff.mp r) (ih rs)
  · intro ready
    induction ready with
    | nil => rfl
    | cons r _ ih => exact repack (run_iff.mpr r) (repack ih rfl)

theorem Series.each (series : Series b hs n) (mem : history ∈ hs) :
    ∃ m, Both b history m := by
  induction series with
  | nil => cases mem
  | cons run _ ih =>
    cases mem with
    | head => exact ⟨_,run⟩
    | tail _ part => exact ih part

theorem all_positions {s : Samples} (ready : Series b s.plan n) (parts : s.plain = xs ++ v::ys) :
    ∃ m, Both b (previous xs ++ [insertThrow,finalNext]) m := by
  apply ready.each
  refine .tail _ (.tail _ ?_)
  rw [parts]
  exact each_fault [] _ _ _

theorem normal_both {s : Samples} (ready : Series b s.plan n) :
    (∃ m, Both b (normal .undef s.plain) m) ∧ (∃ m, Both b (normal s.sent s.replies) m) :=
  ⟨ready.each (.head _),ready.each (.tail _ (.head _))⟩

-- A generator function has a third, ordinary forwarding thunk with
-- direct next/throw behavior. A factory returning an iterator has two
-- forms. Neither closure changes collection counts.
def copies (isGenerator : Bool) (n : Nat) := if isGenerator then n+n+n else n+n

theorem Series.ordinary (seen : Series body hs count) (mem : cs ∈ hs) :
    ∃ n, Played false (initial body) cs (complete n) := by
  obtain ⟨n,both⟩ := seen.each mem
  exact ⟨n,both false⟩

end JsProof.Test262.SmIterationGc
