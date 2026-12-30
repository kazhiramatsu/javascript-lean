import Test262SmClassBuiltinsRest
import Test262SmClassBuiltinsChecks
import Test262SmTargetCallRounds

/-!
The explicit and default constructors share argument expansion, inherited class checks and named property reads. The two Get outcomes are uniquely determined on every loop iteration. Positive limits rule out a vacuous success when the compared properties are crossed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassBuiltins
open Objects
open GeneratorMeta (ascii V key flag num str)
open TypedArrays (Element)

open GeneratorMeta (fn link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmSuperDispatch (Form Plan Invoked forwards)

open SmTargetCall (Rounds)

def expected (left : Bool) := if left then str "A" else str "B"

structure Compare (p : Pair) (_i : Nat) (h t : Store) : Prop where
  same : h = t
  older : Get deny h 16 (key "prop") (.object 16) 2 (.normal (expected p.left),h)
  newer : Get deny h 17 (key "prop") (.object 17) 2 (.normal (expected p.right),h)

def Stable (p : Pair) (l : Layout) :=
  Rounds p.repeats (Compare p) 0 p.repeats (last l) (last l)

theorem compare_iff {p : Pair} {l i} : Compare p i (last l) (last l) ↔
    p.left = true ∧ p.right = false := by
  constructor
  · intro done
    have first := done.older.deterministic (first_tag l)
    have second := done.newer.deterministic (second_tag l)
    constructor
    · cases hit : p.left with
      | true => rfl
      | false => rw [hit] at first;cases first
    · cases hit : p.right with
      | false => rfl
      | true => rw [hit] at second;cases second
  · rintro ⟨yes,no⟩
    refine ⟨rfl,?_,?_⟩
    · rw [yes];exact first_tag _
    · rw [no];exact second_tag _

theorem stable_iff {p : Pair} (l : Layout)
    (positive : 0 < p.repeats) (small : p.repeats ≤ 2^53) :
    Stable p l ↔ p.left = true ∧ p.right = false := by
  constructor
  · intro ok
    obtain ⟨i,h,_,step⟩ := Rounds.last ok positive
    rw [step.same] at step
    exact compare_iff.mp step
  · intro tests
    have advance : ∀ i h, i < p.repeats → h = last l →
        ∃ t, Compare p i h t ∧ t = last l := by
      rintro i _ _ rfl
      exact ⟨_,compare_iff.mpr tests,rfl⟩
    obtain ⟨_,done,rfl⟩ := SmTargetCall.execute (valid:=fun h => h = last l)
      small advance p.repeats (Nat.zero_add _) rfl
    exact done

structure Valid (p : Program) : Prop where
  positive : 0 < p.properties.repeats
  counter : p.properties.repeats ≤ 2^53
  called : p.assertions.called = true
  child : p.assertions.subclass = true
  parent : p.assertions.parent = true

structure Ran (p : Program) (j : Job) : Prop where
  valid : Valid p
  args : Relays j.values sites
  setup : Setup j
  first : Both j (marked j.shape) 10 11
  second : Both j (last j.shape) 13 16
  conditional : j.isArray = true → p.assertions.array = true
  properties : Stable p.properties j.shape

def eligible (p : Program) :=
  decide (0 < p.properties.repeats ∧ p.properties.repeats ≤ 2^53) &&
    p.assertions.called && p.assertions.subclass && p.assertions.parent &&
    p.properties.left && !p.properties.right

def matchesArray (p : Program) (j : Job) := !j.isArray || p.assertions.array

theorem eligible_iff {p} : eligible p = true ↔
    Valid p ∧ p.properties.left = true ∧ p.properties.right = false := by
  simp only [eligible,Bool.and_eq_true_iff,decide_eq_true_eq,Bool.not_eq_true']
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨pos,bound⟩,called⟩,sub⟩,parent⟩,a⟩,b⟩
    exact ⟨⟨pos,bound,called,sub,parent⟩,a,b⟩
  · rintro ⟨v,a,b⟩
    exact ⟨⟨⟨⟨⟨⟨v.positive,v.counter⟩,v.called⟩,v.child⟩,v.parent⟩,a⟩,b⟩

theorem ran_iff {p j} :
    Ran p j ↔ eligible p = true ∧ matchesArray p j = true := by
  constructor
  · intro ok
    refine ⟨eligible_iff.mpr ⟨ok.valid,(stable_iff _ ok.valid.positive ok.valid.counter).mp
      ok.properties⟩,?_⟩
    unfold matchesArray
    cases b : j.isArray with
    | true => rw [ok.conditional b];rfl
    | false => rfl
  · rintro ⟨valid,arr⟩
    obtain ⟨ok,pair⟩ := eligible_iff.mp valid
    refine ⟨ok,relays _,setup _,first_test _,second_test _,?_,
      (stable_iff _ ok.positive ok.counter).mpr pair⟩
    intro test
    rw [matchesArray,test] at arr
    exact arr

end JsProof.Test262.SmClassBuiltins
