import FlowClassRangeInput

/-! The helper reads expected before actual, checks lengths by strict
    equality, rereads actual.length and uses SameValue at each index. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RangeScripts.RangeFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving changed allowed allow found given)
open Flow.Linear.Commands (receipt)
open SearchEffects

open Objects.Assign (lengthKey indexKey)

def lengths (i j : ObjectId) : Code Unit :=
  (value j lengthKey).bind fun b =>
  (value i lengthKey).bind fun a => insist (ArrayScripts.strict b a) (.done ())

theorem lengths_effect (i j h) : effect (lengths i j) h = (Compare.lengths h i j).map receipt := by
  rw [lengths,Compare.lengths]
  apply Flow.Linear.Gate.value (value_effect j lengthKey h)
  intro b t
  apply Flow.Linear.Gate.value (value_effect i lengthKey t)
  intro a u
  dsimp only
  cases ArrayScripts.strict b a <;> rfl

def inspect (i j : ObjectId) (k : Nat) : Code Bool :=
  (value i lengthKey).bind fun
  | .primitive (.number n) => fetch (SearchScripts.naturalIndex n) fun size =>
    if size ≤ k then .done false
    else
      (value j (indexKey k)).bind fun b =>
      (value i (indexKey k)).bind fun a =>
        insist (Properties.same b a) (.done true)
  | _ => .blocked "invalid comparison length"

theorem inspect_effect (i j k h) : effect (inspect i j k) h = Compare.inspect h i j k := by
  rw [inspect,Compare.inspect]
  apply receiving (value_effect i lengthKey h)
  intro v t
  cases v with
  | primitive d => cases d with
    | number n =>
      apply Reads.visit
      intro size
      dsimp only
      by_cases done : size ≤ k
      · rw [ite_eq_left done,ite_eq_left done]; rfl
      rw [ite_eq_right done,ite_eq_right done]
      apply receiving (value_effect j (indexKey k) t)
      intro b u
      apply receiving (value_effect i (indexKey k) u)
      intro a z
      dsimp only
      cases Properties.same b a <;> rfl
    | _ => rfl
  | _ => rfl

theorem next_pair {i j k h z} (seen : Runs machine (inspect i j k) h true z) :
    ∃ n size x t u, Runs machine (value i lengthKey) h (.primitive (.number n)) t ∧
      SearchScripts.naturalIndex n = some size ∧ k < size ∧
      Runs machine (value j (indexKey k)) t x u ∧ Runs machine (value i (indexKey k)) u x z := by
  rw [Flow.Linear.runs_iff,inspect_effect] at seen
  obtain ⟨n,size,x,t,u,len,read,inside,first,second⟩ := Compare.next_pair seen
  refine ⟨n,size,x,t,u,?_,read,inside,?_,?_⟩
  · rw [Flow.Linear.runs_iff,value_effect,len]
  · rw [Flow.Linear.runs_iff,value_effect,first]
  · rw [Flow.Linear.runs_iff,value_effect,second]

def scan (i j : ObjectId) (k : Nat) : Nat → Code Unit
  | 0 => (inspect i j k).bind fun more => insist (!more) (.done ())
  | fuel+1 => (inspect i j k).bind fun more =>
      if more then scan i j (k+1) fuel else .done ()

theorem scan_effect (i j k h fuel) :
    effect (scan i j k fuel) h = (Compare.loop i j h k fuel).map receipt := by
  induction fuel generalizing h k with
  | zero =>
    rw [scan,Compare.loop]
    apply Flow.Linear.Gate.value (inspect_effect i j k h)
    intro more _
    cases more <;> rfl
  | succ fuel ih =>
    rw [scan,Compare.loop]
    apply Flow.Linear.Gate.value (inspect_effect i j k h)
    intro more t
    cases more with
    | false => rfl
    | true => exact ih _ _

def checkElements (i j : ObjectId) (fuel : Nat) : Code Unit :=
  (lengths i j).bind fun _ => scan i j 0 fuel

theorem elements_effect (i j fuel h) :
    effect (checkElements i j fuel) h = (Compare.check h i j fuel).map receipt := by
  rw [checkElements,Compare.check]
  apply Flow.Linear.Framed.then_heap (lengths_effect i j h)
  intro t
  exact scan_effect i j 0 t fuel

theorem elements {i j fuel h t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (checkElements i j fuel) h)
      (Flow.VM.start (.done ()) t) ↔ Compare.Compared h i j fuel t :=
  Flow.VM.execution_iff.trans
    ((Flow.Linear.Commands.exact_run (elements_effect i j fuel h)).trans Compare.check_iff)

end JsProof.Test262.RangeScripts.RangeFlow
