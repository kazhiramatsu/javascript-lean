import FlowCallArgumentsRun

/-!
Complete sources and modes for argument-object scripts. The final state retains the deletion counters, parameter frame, constructor heap or snapshot of each case.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.CallArgumentsComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap Key)
open Objects.Assign (indexKey lengthKey)
open Values (Text)
open GeneratorMeta (V num key str flag)
open FunctionReturn (Frame Env enter)
open FunctionResolution (string)
open FunctionResolutionComposition (CasePlan view view_iff after next peeking accessing fetching seeing some_bind)
open CallArguments (Mode State Store make count readKey readAt start)
variable {A B S : Type} {s t u : State} {h g : Store}
  {strict : Bool} {p : CallArguments.Program}

open CallArguments (lex check)
abbrev parse := CallArguments.read

def Observed (strict : Bool) (p : Script) :=
  ∃ t, (run strict p).Trace p.required t

theorem check_iff (perm : p.mode.includes strict = true) :
    check p = true ↔ Observed strict p := (CallArguments.check_iff perm).trans run_iff.symm

def Pass (m : Mode) (strict : Bool) (src : String) :=
  m.includes strict = true ∧ ∃ ts p, LexedWith lex strict src ts ∧
    parse m ts = some p ∧ Observed strict p

theorem pass_iff {m src} : Pass m strict src ↔ CallArguments.Pass m strict src :=
  and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => run_iff

theorem pass {m : Mode} {strict : Bool} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse m ts = some p)
    (ok : check p = true) (mode : m.includes strict = true) : Pass m strict (script strict raw) := by
  have perm : p.mode.includes strict = true := (CallArguments.read_iff.mp parsed).2.symm ▸ mode
  exact ⟨mode,ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff perm).mp ok⟩

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse .both ts = some p)
    (ok : check p = true) (strict : Bool) : Pass .both strict (script strict raw) :=
  pass bind comment tokens parsed ok rfl

theorem replay {m src} (ok : Pass m strict src) :
    m.includes strict = true ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse m ts = some p ∧
      check p = true := CallArguments.replay (pass_iff.mp ok)

theorem Pass.result {m src} (ok : Pass m strict src) :
    ∃ ts p t, LexedWith lex strict src ts ∧ CallArguments.grammar ts = some (p,[]) ∧
      p.mode = m ∧ p.actual = p.required ∧ (run strict p).Trace p.actual t ∧
      ∀ us u, (run strict p).Trace us u → us = p.required ∧ u = t := by
  obtain ⟨ts,p,lexed,parsed,mode,eq,same⟩ := (pass_iff.mp ok).result
  obtain ⟨t,ran⟩ := run_iff.mpr eq
  refine ⟨ts,p,t,lexed,parsed,mode,same,same.symm ▸ ran,?_⟩
  intro us u other
  exact unique other ran

theorem Pass.sloppy {src} (ok : Pass .sloppy strict src) : strict = false :=
  (pass_iff.mp ok).sloppy

end JsProof.Test262.CallArgumentsComposition
