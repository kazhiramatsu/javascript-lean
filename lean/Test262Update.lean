import Test262UpdateStep
import Test262UpdateRead

/-!
Whole Script certification. A successful proof includes every statement
and checks that the program has an update and an observation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Update
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Update (Operation Direction Position Actions)
open ObjectBox (World State Brand lookup put)


inductive Executed : World → List Command → World → Prop where
  | done : Executed h [] h
  | next : Step h c u → Executed u cs t → Executed h (c::cs) t

def Passed (p : Program) (t : World) : Prop :=
  p.commands.any Command.observes = true ∧ p.commands.any Command.updates = true ∧
    Executed (start p.commands) p.commands t

variable {h t u : World} {cs : List Command} {p : Program}

theorem execute_iff : process h cs = some t ↔ Executed h cs t := by
  constructor
  · induction cs generalizing h with
    | nil => intro ok; cases ok; exact .done
    | cons c cs ih =>
      rw [process]
      intro ok
      obtain ⟨s,one,more⟩ := unpack ok
      exact .next (step_iff.mp one) (ih more)
  · intro ok
    induction ok with
    | done => rfl
    | next first _ ih => rw [process]; exact repack (step_iff.mpr first) ih

theorem run_iff : p.run = some t ↔ Executed (start p.commands) p.commands t := execute_iff

theorem Executed.unique (a : Executed h cs t) (b : Executed h cs u) : t = u :=
  Option.some.inj ((execute_iff.mpr a).symm.trans (execute_iff.mpr b))

theorem Executed.focus {front back : List Command} {c : Command}
    (ran : Executed h (front ++ c::back) t) :
    ∃ before after, Executed h front before ∧ Step before c after ∧ Executed after back t := by
  induction front generalizing h with
  | nil => cases ran with | next step more => exact ⟨_,_,.done,step,more⟩
  | cons x xs ih =>
    rw [List.cons_append] at ran
    cases ran with
    | next step more =>
      obtain ⟨before,after,pre,atStep,post⟩ := ih more
      exact ⟨before,after,.next step pre,atStep,post⟩

theorem Executed.check {front back : List Command} {mode : Compound.Comparison}
    {e : Expr} {expect : Expected}
    (ran : Executed h (front ++ .check mode e expect :: back) t) :
    ∃ before after actual wanted,
      Executed h front before ∧ Viewed before e actual after ∧
      expect.result = some wanted ∧ mode.test actual wanted = true ∧ Executed after back t := by
  obtain ⟨before,after,pre,atStep,post⟩ := ran.focus
  cases atStep with
  | check seen value matched => exact ⟨_,_,_,_,pre,seen,value,matched,post⟩

theorem check_iff : p.check = true ↔ ∃ last, Passed p last := by
  rw [Program.check,Bool.and_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨seen,used⟩,result⟩
    cases hit : p.run with
    | none => rw [hit] at result; cases result
    | some => exact ⟨_,seen,used,run_iff.mp hit⟩
  · rintro ⟨t,seen,used,executed⟩
    exact ⟨⟨seen,used⟩,by rw [run_iff.mpr executed]; rfl⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p h, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p h

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check = true) (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨h,ok⟩ := check_iff.mp checked
  exact ⟨ts,p,h,lexedWith lexAll bind comment lex strict,read,ok⟩
end JsProof.Test262.Update
