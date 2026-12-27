import Test262CompoundRead
import Test262CompoundStep

/-!
The complete parsed Script must contain both an update and an
observation. Every command, including the computations producing the
assertion arguments, belongs to a single ordered execution.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Compound
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Compound (Operator Binary Actions Arithmetic)
open ObjectBox (World State Brand lookup put)
inductive Trace (rel : World → Command → World → Prop) : World → List Command → World → Prop where
  | done {h : World} : Trace rel h [] h
  | next {h u t : World} {c : Command} {cs : List Command} :
      rel h c u → Trace rel u cs t → Trace rel h (c::cs) t

abbrev Prepared := Trace (fun h c t => prepare h c = some t)
abbrev Ran := Trace Step

variable {cs : List Command} {h t u : World} {p : Program}

theorem process_iff {next : World → Command → Option World}
    {rel : World → Command → World → Prop}
    (bridge : ∀ h c t, next h c = some t ↔ rel h c t) :
    process next h cs = some t ↔ Trace rel h cs t := by
  constructor
  · induction cs generalizing h with
    | nil => intro ok; cases ok; exact .done
    | cons c cs ih =>
      rw [process]
      intro ok
      obtain ⟨s,one,more⟩ := unpack ok
      exact .next ((bridge _ _ _).mp one) (ih more)
  · intro ok
    induction ok with
    | done => rfl
    | next first _ ih => rw [process]; exact repack ((bridge _ _ _).mpr first) ih

theorem prepare_iff : process prepare h cs = some t ↔ Prepared h cs t :=
  process_iff (fun _ _ _ => Iff.rfl)

theorem execute_iff : process step h cs = some t ↔ Ran h cs t :=
  process_iff (fun _ _ _ => step_iff)

theorem run_iff : p.run = some t ↔ ∃ start, Prepared ObjectBox.initial p.commands start ∧ Ran start p.commands t := by
  rw [Program.run]
  constructor
  · intro ok
    obtain ⟨start,init,steps⟩ := unpack ok
    exact ⟨start,prepare_iff.mp init,execute_iff.mp steps⟩
  · rintro ⟨start,init,steps⟩
    exact repack (prepare_iff.mpr init) (execute_iff.mpr steps)

theorem Ran.unique (a : Ran h cs t) (b : Ran h cs u) : t = u :=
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




def Program.Success (p : Program) : Prop :=
  p.commands.any Command.observes = true ∧ p.commands.any Command.updates = true ∧
    ∃ start last, Prepared ObjectBox.initial p.commands start ∧ Ran start p.commands last

theorem check_iff : p.check = true ↔ p.Success := by
  rw [Program.check,Bool.and_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨seen,used⟩,done⟩
    cases hit : p.run with
    | none => rw [hit] at done; cases done
    | some last =>
      obtain ⟨start,init,steps⟩ := run_iff.mp hit
      exact ⟨seen,used,start,last,init,steps⟩
  · rintro ⟨seen,used,start,last,init,steps⟩
    refine ⟨⟨seen,used⟩,?_⟩
    rw [run_iff.mpr ⟨start,init,steps⟩]
    rfl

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
      Prepared ObjectBox.initial p.commands start ∧ Ran start p.commands last ∧
      ∀ front c back, p.commands = front ++ c::back →
        ∃ before after, Ran start front before ∧ Step before c after ∧ Ran after back last := by
  obtain ⟨ts,p,lex,read,_,_,start,last,init,ran⟩ := accepted
  refine ⟨ts,p,start,last,lex,read,init,ran,?_⟩
  intro front c back split
  rw [split] at ran
  exact ran.focus

theorem Evaluates.binary {x : String} {arg : Operand} {b : Binary} {v : V}
    (ok : Evaluates h (.update x (.binary b) arg) v t) :
    ∃ old right y z,
      ObjectBox.lookup h x = some old ∧ evaluate h arg = some (right,y) ∧
      Objects.Compound.Calculated arithmetic b y old right (.normal v,z) ∧
      t = put z x v := by
  cases ok with
  | update assignment =>
    obtain ⟨l,_,r,old,_,right,y,z,left,get,op,calculation,set⟩ :=
      Objects.Compound.binary_success assignment
    change resolve h x = _ at left
    rw [resolve] at left
    obtain ⟨_,_,ok⟩ := unpack left
    cases ok
    change read h x = _ at get
    rw [read] at get
    obtain ⟨_,lookup,ok⟩ := unpack get
    cases ok
    change rhs h arg = _ at op
    rw [rhs] at op
    obtain ⟨⟨_,_⟩,operand,ok⟩ := unpack op
    cases ok
    change write z x v = _ at set
    rw [write] at set
    obtain ⟨_,_,ok⟩ := unpack set
    cases ok
    exact ⟨_,_,_,_,lookup,operand,Objects.Compound.calculate_iff.mp calculation,rfl⟩
end JsProof.Test262.Compound
