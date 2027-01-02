import FlowClassStringPatternPairFields

/-! One pipeline for checked and observed programs. Matching the
    actual result runs to completion before the constructor and
    exec used to compute the expected result. Distinct result
    identities are checked before either array is read. -/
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

def program (p : Program) (start : Code V) (lhs rhs : Site) (size : Option Nat) : Code Unit :=
  start.bind fun v =>
    (left lhs v p.first).bind fun a =>
      (right rhs p.second p.right).bind fun b =>
        (expectTrue (decide (a ≠ b))).bind fun _ => checkFields ⟨a,b⟩ size

def Replay (p : Program) (start : Code V) (lhs rhs : Site) (size : Option Nat) (t : World) :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (program p start lhs rhs size) initial) (Flow.VM.start (.done ()) t)

def Complete (p : Program) :=
  ∃ lhs rhs n t, Replay p (base p.left) lhs rhs (some n) t

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨lhs,rhs,n,t,trace⟩
    obtain ⟨v,h,start,rest⟩ := Flow.Runs.bind_iff.mp (Flow.VM.execution_iff.mp trace)
    obtain ⟨a,w,actual,next⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨b,u,expected,finish⟩ := Flow.Runs.bind_iff.mp next
    obtain ⟨_,_,test,done⟩ := Flow.Runs.bind_iff.mp finish
    obtain ⟨yes,rfl⟩ := (Confirms.test ..).run.mp test
    exact ⟨v,h,a,w,b,_,base_iff.mp start,left_iff.mp ⟨lhs,actual⟩,right_iff.mp ⟨rhs,expected⟩,
      of_decide_eq_true yes,(observed_at.mp ⟨n,done⟩).1⟩
  rintro ⟨v,h,a,w,b,u,start,actual,expected,yes,done⟩
  obtain ⟨lhs,act⟩ := left_iff.mpr actual
  obtain ⟨rhs,want⟩ := right_iff.mpr expected
  obtain ⟨n,seen⟩ := observed_at.mpr ⟨done,rfl⟩
  exact ⟨lhs,rhs,n,u,Flow.VM.execution_iff.mpr (.bind (base_iff.mpr start)
    (.bind act (.bind want (.bind ((Confirms.test ..).run.mpr ⟨decide_eq_true yes,rfl⟩) seen))))⟩

def Trace (p : Program) (t : World) :=
  Replay p (checkedBase p.left) .allocate .allocate none t

theorem final_heap {p t} : Trace p t ↔ ∃ v h a u b,
    receive p.left = some (v,h) ∧ matched h v p.first = some (a,u) ∧
    executed u p.second p.right = some (b,t) ∧ a ≠ b ∧ fields t ⟨a,b⟩ = true := by
  constructor
  · intro trace
    obtain ⟨v,h,start,rest⟩ := Flow.Runs.bind_iff.mp (Flow.VM.execution_iff.mp trace)
    obtain ⟨a,w,first,next⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨b,u,second,finish⟩ := Flow.Runs.bind_iff.mp next
    obtain ⟨_,_,test,done⟩ := Flow.Runs.bind_iff.mp finish
    obtain ⟨yes,rfl⟩ := (Confirms.test ..).run.mp test
    obtain ⟨seen,rfl⟩ := (checkFields_effect ..).run.mp done
    exact ⟨v,h,a,w,b,base_exact.mp start,left_exact.mp first,right_exact.mp second,
      of_decide_eq_true yes,seen⟩
  rintro ⟨v,h,a,u,b,start,first,second,yes,seen⟩
  exact Flow.VM.execution_iff.mpr (.bind (base_exact.mpr start)
    (.bind (left_exact.mpr first) (.bind (right_exact.mpr second)
      (.bind ((Confirms.test ..).run.mpr ⟨decide_eq_true yes,rfl⟩)
        ((checkFields_effect ..).run.mpr ⟨seen,rfl⟩)))))

theorem check_iff {p} : (∃ t, Trace p t) ↔ check p = true := by
  constructor
  · rintro ⟨t,trace⟩
    obtain ⟨v,h,a,u,b,start,first,second,yes,seen⟩ := final_heap.mp trace
    rw [check,execute,start]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [first]
    dsimp only [Option.bind_some]
    rw [second]
    dsimp only [Option.bind_some]
    rw [decide_eq_true yes,seen]
    rfl
  intro ok
  have accepted : execute p = some true := by
    cases ran : execute p with
    | none => rw [check,ran] at ok; cases ok
    | some b => rw [check,ran] at ok; exact congrArg some ok
  obtain ⟨⟨v,h⟩,start,rest⟩ := Assign.bind_some_iff.mp accepted
  obtain ⟨⟨a,u⟩,first,tail⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨b,t⟩,second,next⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨_,test,done⟩ := Assign.bind_some_iff.mp next
  exact ⟨t,final_heap.mpr ⟨v,h,a,u,b,start,first,second,
    of_decide_eq_true (GeneratorMeta.guarded test),Option.some.inj done⟩⟩

end JsProof.Test262.StringPatternPair.PairFlow
