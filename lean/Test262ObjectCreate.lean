import Test262ObjectCreateRead
import Test262ObjectCreateCommands

/-!
An exact Script, including its declaration instantiation, ordered execution
and observed assertions or explicit completion obligation. Neither the declaration nor execution
state can be replaced by a different heap from an unrelated evaluation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectCreate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
variable {p : Program} {h t u : World}

def Program.Success (p : Program) : Prop :=
  p.interesting = true ∧
    ∃ start last, Prepared initial p.commands start ∧ Ran start p.commands last

theorem run_iff : p.run = some t ↔
    ∃ start, Prepared initial p.commands start ∧ Ran start p.commands t := by
  rw [Program.run]
  constructor
  · intro ok
    obtain ⟨start,init,steps⟩ := unpack ok
    exact ⟨start,instantiate_iff.mp init,execute_iff.mp steps⟩
  · rintro ⟨start,init,steps⟩
    exact repack (instantiate_iff.mpr init) (execute_iff.mpr steps)

theorem check_iff : p.check = true ↔ p.Success := by
  rw [Program.check,Bool.and_eq_true]
  constructor
  · rintro ⟨seen,done⟩
    cases hit : p.run with
    | none => rw [hit] at done; cases done
    | some last =>
      obtain ⟨start,init,steps⟩ := run_iff.mp hit
      exact ⟨seen,start,last,init,steps⟩
  · rintro ⟨seen,start,last,init,steps⟩
    refine ⟨seen,?_⟩
    rw [run_iff.mpr ⟨start,init,steps⟩]
    rfl

theorem Prepared.unique {cs} (a : Prepared h cs t) (b : Prepared h cs u) : t = u :=
  Option.some.inj ((instantiate_iff.mpr a).symm.trans (instantiate_iff.mpr b))

theorem Ran.unique {cs} (a : Ran h cs t) (b : Ran h cs u) : t = u :=
  Option.some.inj ((execute_iff.mpr a).symm.trans (execute_iff.mpr b))

theorem Ran.focus {front back : List Command} {c : Command}
    (ran : Ran h (front ++ c::back) t) :
    ∃ before after, Ran h front before ∧ Step before c after ∧ Ran after back t := by
  induction front generalizing h with
  | nil =>
    cases ran with
    | next step more => exact ⟨_,_,.done,step,more⟩
  | cons x xs ih =>
    rw [List.cons_append] at ran
    cases ran with
    | next step more =>
      obtain ⟨before,after,pre,atStep,post⟩ := ih more
      exact ⟨before,after,.next step pre,atStep,post⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Success

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,read,check_iff.mp checked⟩

theorem Pass.calls {strict src} (accepted : Pass strict src) :
    ∃ ts p start last, LexedWith lexAll strict src ts ∧ parse ts = some p ∧
      Prepared initial p.commands start ∧ Ran start p.commands last ∧
      ∀ front c back, p.commands = front ++ c::back →
        ∃ before after, Ran start front before ∧ Step before c after ∧ Ran after back last := by
  obtain ⟨ts,p,lex,read,_,start,last,init,ran⟩ := accepted
  refine ⟨ts,p,start,last,lex,read,init,ran,?_⟩
  intro front c back split
  rw [split] at ran
  exact ran.focus
end JsProof.Test262.ObjectCreate
