import Test262CompoundAccessRun

/-!
A designated TypeError cannot be substituted for a thrown object
whose constructor is the user-defined function, or conversely.
Each accepted trial retains the state passed to the next trial.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundAccess
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Compound (Operator)
open Objects.Compound.Property (Hooks Expression)

def Run.Executed (p : Run) := Objects.Compound.Executes p.actions p.op p.start

def Trial.Passed (strict : Bool) (h : World) (trial : Trial) (t : World) : Prop :=
  ∃ out, (trial.plan strict h).Executed (out,t) ∧ Matches trial.expected (out,t)

inductive PassedTrials (strict : Bool) : World → List Trial → World → Prop where
  | done : PassedTrials strict h [] h
  | next : trial.Passed strict h t → PassedTrials strict t rest u →
      PassedTrials strict h (trial::rest) u

variable {p : Run} {v : V} {h t u : World} {expected : Expected}
  {trial : Trial} {trials : List Trial} {strict : Bool}

theorem exec_iff {result : Outcome State V} :
    p.exec = some result ↔ p.Executed result :=
  Objects.Compound.run_iff

theorem success_iff : p.success = some (v,t) ↔ p.Executed (.normal v,t) := by
  rw [Run.success]
  constructor
  · intro ok
    obtain ⟨⟨out,_⟩,hit,done⟩ := unpack ok
    cases out <;> cases done
    exact exec_iff.mp hit
  · intro proof
    rw [exec_iff.mpr proof]; rfl

theorem matches_iff {out : Objects.Completion V} :
    matchError expected (out,h) = some t ↔ Matches expected (out,h) ∧ t = h := by
  cases out with
  | normal => exact ⟨(fun bad => by cases bad), fun bad => False.elim bad.1⟩
  | typeError =>
    cases expected with
    | typeError => exact ⟨fun ok => ⟨rfl,(Option.some.inj ok).symm⟩,by rintro ⟨_,rfl⟩; rfl⟩
    | dummy => exact ⟨(fun bad => by cases bad),fun bad => by cases bad.1⟩
  | throwValue error =>
    cases error with
    | primitive | symbol => exact ⟨(fun bad => by cases bad), fun bad => False.elim bad.1⟩
    | object i =>
      cases expected with
      | typeError => exact ⟨(fun bad => by cases bad),fun bad => by cases bad.1.1⟩
      | dummy =>
        change (do
          let wanted ← ObjectBox.lookup h "DummyError"
          let got ← ObjectBox.read h i (key "constructor")
          guard (decide (got = wanted))
          return h) = some t ↔ _
        constructor
        · intro ok
          obtain ⟨_,wanted,next⟩ := unpack ok
          obtain ⟨_,got,next⟩ := unpack next
          obtain ⟨_,matchCtor,done⟩ := unpack next
          cases done
          have eq := of_decide_eq_true (guarded matchCtor)
          rw [eq] at got
          exact ⟨⟨rfl,_,wanted,got⟩,rfl⟩
        · rintro ⟨⟨_,ctor,wanted,got⟩,rfl⟩
          refine repack wanted (repack got (repack (x := ()) ?_ rfl))
          rw [decide_eq_true (rfl : ctor = ctor)]; rfl

theorem trial_iff : trial.check strict h = some t ↔ trial.Passed strict h t := by
  rw [Trial.check]
  constructor
  · intro ok
    obtain ⟨⟨out,u⟩,hit,done⟩ := unpack ok
    obtain ⟨matchCtor,rfl⟩ := matches_iff.mp done
    exact ⟨out,exec_iff.mp hit,matchCtor⟩
  · rintro ⟨out,hit,done⟩
    exact repack (exec_iff.mpr hit) (matches_iff.mpr ⟨done,rfl⟩)

theorem trials_iff :
    checkTrials strict h trials = some t ↔ PassedTrials strict h trials t := by
  constructor
  · induction trials generalizing h with
    | nil => intro ok; cases ok; exact .done
    | cons trial rest ih =>
      rw [checkTrials]
      intro ok
      obtain ⟨_,one,more⟩ := unpack ok
      exact .next (trial_iff.mp one) (ih more)
  · intro p
    induction p with
    | done => rfl
    | next first _ ih => rw [checkTrials]; exact repack (trial_iff.mpr first) ih
end JsProof.Test262.CompoundAccess
