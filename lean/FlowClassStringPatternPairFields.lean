import FlowClassStringPatternPairWalk

/-! The checker chooses an own Array length. The declarative limit
    comes from an ordinary property read. Preserve the distinction
    while sharing the same field reads and comparison loop. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternPair.PairFlow
open Objects
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
open StringPattern (initial)
open StringPatternValues.ValueFlow (load_iff read_exact lengthCheck length_iff)
open RegExpMatch.AccessFlow (load)
open RegExpArray (Pair guardAt)

open RegExpUnit (indexKey inputKey)

def header (p : Pair) : Code Unit :=
  ((cell p Assign.lengthKey).bind fun _ => cell p indexKey).bind fun _ => cell p inputKey

def seen (p : Pair) (h : World) : Bool :=
  compare h p Assign.lengthKey && compare h p indexKey && compare h p inputKey

theorem header_effect (p h) : Confirms h (header p) (seen p h) :=
  ((cell_effect ..).conj (cell_effect ..)).conj (cell_effect ..)

def visitAll (p : Pair) (n : Nat) : Code Unit :=
  (expectTrue (decide (n ≤ 64))).bind fun _ => visit p n 0 n

theorem visit_all (p n h) :
    Confirms h (visitAll p n) (decide (n ≤ 64) && loop h p n 0 n) :=
  (Confirms.test ..).conj (visit_effect ..)

def arrayLength (p : Pair) : Code Unit :=
  .read fun h => fetch ((h.node p.expected).bind Arrays.lengthOf) fun r => visitAll p r.1

def checkFields (p : Pair) (size : Option Nat) :=
  (header p).bind fun _ => match size with
  | none => arrayLength p
  | some n => visitAll p n

theorem checkFields_effect (p h) : Confirms h (checkFields p none) (fields h p) := by
  apply (header_effect ..).conj
  rw [Confirms,arrayLength,effect]
  cases (h.node p.expected).bind Arrays.lengthOf with
  | none => rfl
  | some r => cases r; exact visit_all ..

theorem observed_at {p h t} :
    (∃ n, Flow.Runs machine (checkFields p (some n)) h () t) ↔ Observed h p ∧ t = h := by
  have atSize (n : Nat) : Flow.Runs machine (checkFields p (some n)) h () t ↔
      ((Compared h p Assign.lengthKey ∧ Compared h p indexKey) ∧ Compared h p inputKey) ∧
        (n ≤ 64 ∧ Iterated h p n 0) ∧ t = h := by
    dsimp only [checkFields]
    rw [((header_effect p h).conj (visit_all p n h)).run,seen,Bool.and_eq_true,Bool.and_eq_true,
      Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,loop_iff (Nat.zero_add n),
      compared_iff,compared_iff,compared_iff,and_assoc]
  constructor
  · rintro ⟨n,ok⟩
    obtain ⟨⟨⟨l,i⟩,s⟩,items,rfl⟩ := (atSize n).mp ok
    exact ⟨⟨l,i,s,n,items⟩,rfl⟩
  rintro ⟨⟨l,i,s,n,items⟩,rfl⟩
  exact ⟨n,(atSize n).mpr ⟨⟨⟨l,i⟩,s⟩,items,rfl⟩⟩

end JsProof.Test262.StringPatternPair.PairFlow
