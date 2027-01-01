import FlowAssignExprCommand
import FlowSeries

/-!
Prepare every var declaration before evaluating any commands. A program
can be split anywhere in the execution phase, preserving the entire
intermediate world. Parsing and the observation and update gates remain
those of the original compound assignment profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.CompoundComposition
open Values Objects
open JsProof.Test262.Compound
open ObjectBox (World State)
open GeneratorMeta (V flag num)
open Objects.Compound (Operator Binary Actions Arithmetic)
open Flow.Effect (Implements)
open Flow.ObjectEffect (normal inspect require)
open Flow (Runs)

variable {sys : Runtime} {h t u : World} {p : Compound.Program}
  {cs xs ys : List Command} {strict : Bool}

def setup : List Command → Code Unit := Flow.Series.compile declare

def compile : List Command → Code Unit := Flow.Series.compile command

def Executes (h : World) (cs : List Command) (t : World) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start (compile cs) h)
    (Flow.VM.start (.done ()) t)

theorem series_iff {one : Command → Code Unit} {rel : World → Command → World → Prop}
    (ok : ∀ {s c v}, Runs sys (one c) s () v ↔ rel s c v) :
    Runs sys (Flow.Series.compile one cs) h () t ↔ Compound.Trace rel h cs t := by
  induction cs generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun e => by cases e; exact .done,fun p => by cases p; rfl⟩
  | cons c rest ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,head,tail⟩; exact .next (ok.mp head) (ih.mp tail)
    · intro trace
      cases trace with
      | next head tail => exact ⟨_,ok.mpr head,ih.mpr tail⟩

theorem setup_iff : Runs sys (setup cs) h () t ↔ Prepared h cs t :=
  series_iff declaration_iff

theorem sequence_iff : Runs sys (compile cs) h () t ↔ Ran h cs t :=
  series_iff command_iff

theorem execution_iff : Executes h cs t ↔ Ran h cs t :=
  Flow.VM.execution_iff.trans sequence_iff

theorem append_iff : Executes h (xs ++ ys) t ↔
    ∃ mid, Executes h xs mid ∧ Executes mid ys t :=
  Flow.Series.trace_append

theorem focus_iff {c : Command} : Executes h (xs ++ c::ys) t ↔
    ∃ before after, Executes h xs before ∧ Step before c after ∧ Executes after ys t := by
  rw [append_iff]
  constructor
  · rintro ⟨_,a,b⟩
    cases execution_iff.mp b with
    | next head rest => exact ⟨_,_,a,head,execution_iff.mpr rest⟩
  · rintro ⟨_,_,a,b,c⟩
    exact ⟨_,a,execution_iff.mpr (.next b (execution_iff.mp c))⟩

theorem unique (a : Executes h cs t) (b : Executes h cs u) : t = u :=
  (execution_iff.mp a).unique (execution_iff.mp b)

theorem wp_iff {post : Flow.Post World Unit} :
    Flow.wp sys (compile cs) post h ↔ ∃ t, Executes h cs t ∧ post () t := by
  constructor
  · rintro ⟨⟨⟩,_,ok,valid⟩
    exact ⟨_,execution_iff.mpr (sequence_iff.mp ok),valid⟩
  · rintro ⟨_,ok,valid⟩
    exact ⟨(),_,sequence_iff.mpr (execution_iff.mp ok),valid⟩

theorem compose {pre mid : World → Prop} {post : Flow.Post World Unit}
    (first : Flow.Triple sys pre (compile xs) (fun _ h => mid h))
    (second : Flow.Triple sys mid (compile ys) post) :
    Flow.Triple sys pre (compile (xs ++ ys)) post := by
  intro s holds
  obtain ⟨u,head,boundary⟩ := wp_iff.mp (first s holds)
  obtain ⟨t,tail,valid⟩ := wp_iff.mp (second u boundary)
  exact wp_iff.mpr ⟨t,append_iff.mpr ⟨u,head,tail⟩,valid⟩

def scriptPlan (p : Compound.Program) : Code Unit :=
  (setup p.commands).bind fun _ => compile p.commands

def File (p : Compound.Program) (t : World) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start (scriptPlan p) ObjectBox.initial)
    (Flow.VM.start (.done ()) t)

theorem file_iff : File p t ↔
    ∃ start, Prepared ObjectBox.initial p.commands start ∧ Executes start p.commands t := by
  rw [File,Flow.VM.execution_iff,scriptPlan,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,init,body⟩
    exact ⟨_,setup_iff.mp init,execution_iff.mpr (sequence_iff.mp body)⟩
  · rintro ⟨_,init,body⟩
    exact ⟨(),_,setup_iff.mpr init,sequence_iff.mpr (execution_iff.mp body)⟩

theorem final_iff : File p t ↔ p.run = some t :=
  file_iff.trans ((exists_congr fun _ => and_congr_right fun _ => execution_iff).trans
    Compound.run_iff.symm)

def Accepted (p : Compound.Program) : Prop :=
  p.commands.any Command.observes = true ∧ p.commands.any Command.updates = true ∧ ∃ t, File p t

theorem accepted_iff : Accepted p ↔ p.Success := by
  constructor
  · rintro ⟨seen,used,_,file⟩
    obtain ⟨_,init,ran⟩ := file_iff.mp file
    exact ⟨seen,used,_,_,init,execution_iff.mp ran⟩
  · rintro ⟨seen,used,_,_,init,ran⟩
    exact ⟨seen,used,_,file_iff.mpr ⟨_,init,execution_iff.mpr ran⟩⟩

theorem check_iff : p.check = true ↔ Accepted p :=
  Compound.check_iff.trans accepted_iff.symm

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Accepted p

theorem pass_iff {effective : String} : Pass strict effective ↔ Compound.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => accepted_iff

theorem pass {src header body : String} {ts : Tokens} {p : Compound.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,read,check_iff.mp checked⟩

end JsProof.Test262.CompoundComposition
