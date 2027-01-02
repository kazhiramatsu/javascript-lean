import FlowFunctionNewRun

/-!
Whole-source connection for both ordinary constructor profiles.
The callback implementations are universally quantified. A single
witness fixes the exact final state and agrees with all callbacks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNewComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap Calls Key)
open Values (Text)
open GeneratorMeta (V num key str flag)
open FunctionNew (Form Store Reading Mode string)
variable {S : Type} {h t u : Heap S} {call : Calls S} {i j : ObjectId}
  {x y : V} {mode : Mode} {p : FunctionNew.Program}
open FunctionNew (start prepared born factory)
open FunctionNew.Run (typeName present)
open EvalBaseComposition (construct construct_iff)
open FunctionNew.Accessor (State Where Memory withBoth expect fields ready afterProbe final)
variable {hooks : Calls State} {where_ : Where}

open FunctionNew (check lex)

def Observed (p : FunctionNew.Program) :=
  ∀ call hooks, ∃ z, Trace (run call hooks p) initial p.required z

theorem check_iff : check p = true ↔ Observed p := by
  constructor
  · intro ok call hooks
    exact ⟨_,run_iff.mpr ⟨(FunctionNew.Run.equivalent call hooks).mp ok,rfl⟩⟩
  · intro valid
    let hooks : Calls State := fun _ _ _ h => (.typeError,h)
    obtain ⟨z,ran⟩ := valid FunctionNew.deny hooks
    exact (FunctionNew.Run.equivalent _ _).mpr (run_iff.mp ran).1

theorem observed_iff : Observed p ↔ FunctionNew.Observed p :=
  check_iff.symm.trans FunctionNew.check_iff

def Pass (m : Mode) (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ FunctionNew.read m ts = some p ∧ Observed p

theorem pass_iff {m strict src} : Pass m strict src ↔ FunctionNew.Pass m strict src :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => observed_iff

theorem pass_both {m : Mode} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : FunctionNew.read m ts = some p)
    (ok : check p = true) (strict : Bool) : Pass m strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay {m strict src} (ok : Pass m strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ FunctionNew.read m ts = some p ∧ check p = true :=
  FunctionNew.replay (pass_iff.mp ok)

theorem Pass.result {m strict src} (ok : Pass m strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ FunctionNew.Read.grammar m ts = some (p,[]) ∧ p.mode = m ∧
      ∀ call hooks, p.steps call hooks ∧
        Trace (run call hooks p) initial p.required (post p) := by
  obtain ⟨ts,p,tokens,read,mode,result⟩ := (pass_iff.mp ok).result
  exact ⟨ts,p,tokens,read,mode,fun a b => ⟨(result a b).1,run_iff.mpr ⟨(result a b).2,rfl⟩⟩⟩

end JsProof.Test262.FunctionNewComposition
