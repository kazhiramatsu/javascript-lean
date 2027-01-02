import FlowFunctionComputeRun

/-!
Complete scripts retain the VM state after all successful comparisons.
The source relation carries the same grammar, strictness and exact
recursive integer witnesses as the original evaluator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionComputeComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap)
open Values (Number Text)
open GeneratorMeta (V num key str flag)
open FunctionReturn (Frame enter)
open FunctionResolution (string)
open FunctionResolutionComposition (CasePlan view view_iff after next peeking accessing fetching seeing some_bind)
open FunctionCompute (Agrees)
open FunctionCompute.Recursive (Form Closure Answer point smaller finish prepare exactAt target)
variable {A B S W : Type} {p : FunctionCompute.Program} {strict : Bool} {form : Form}

open FunctionCompute (lex parse grammar check)

def checked (strict : Bool) (p : FunctionCompute.Program) : Code (run strict p).Storage Unit :=
  (run strict p).program.bind fun xs => compare xs p.required

def Observed (strict : Bool) (p : FunctionCompute.Program) :=
  ∃ t, Trace (checked strict p) (run strict p).initial () t

theorem observed_iff : Observed strict p ↔ FunctionCompute.Observed strict p := by
  constructor
  · rintro ⟨t,ok⟩
    obtain ⟨xs,u,ran,seen⟩ := bind_iff.mp ok
    exact ⟨xs,run_iff.mp ⟨u,ran⟩,(compare_iff.mp seen).1⟩
  · rintro ⟨xs,ran,seen⟩
    obtain ⟨t,work⟩ := run_iff.mpr ran
    exact ⟨t,bind_iff.mpr ⟨xs,t,work,compare_iff.mpr ⟨seen,rfl⟩⟩⟩

theorem check_iff : check p = true ↔ Observed strict p :=
  FunctionCompute.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed strict p

theorem pass_iff {src} : Pass strict src ↔ FunctionCompute.Pass strict src :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => observed_iff

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay {src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  FunctionCompute.replay (pass_iff.mp ok)

theorem Pass.result {src} (ok : Pass strict src) :
    ∃ ts p xs t, LexedWith lex strict src ts ∧ grammar ts = some (p,[]) ∧
      (run strict p).Trace xs t ∧ Trace (compare xs p.required) t () t ∧
      p.actual = some xs ∧ Agrees xs p.required ∧
      ∀ ys u, (run strict p).Trace ys u → ys = xs ∧ u = t := by
  obtain ⟨ts,p,xs,lexed,parsed,ran,agree⟩ := (pass_iff.mp ok).result
  obtain ⟨t,work⟩ := run_iff.mpr ran
  exact ⟨ts,p,xs,t,lexed,parsed,work,compare_iff.mpr ⟨agree,rfl⟩,
    (FunctionCompute.runs ..).symm.trans ran,agree,fun _ _ other => unique other work⟩

theorem Observed.expected_integer {depth n}
    (ok : Observed strict (.factorial form depth n)) :
    NumberOps.Exact (.number (.ofNat n))
      ((FunctionCompute.Recursive.factorial (form.stopping+depth) : Nat) : Int) :=
  (observed_iff.mp ok).expected_integer

end JsProof.Test262.FunctionComputeComposition
