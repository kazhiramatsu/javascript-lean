import FlowGlobalVisibilityRun

/-!
The original global visibility checks hold exactly when these plans
execute for every intrinsic address assignment and every hook. A
direct eval keeps its source, inner tokens and lexical scope intact.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalVisibilityComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object Key ObjectId Calls)
open Values (Text)
open GeneratorMeta (V)
open Constants (Addresses Site)
open GlobalVisibility (Store Binding Related Hidden Loop Known Installed Readable Checks
  Setup ObjectAt varKey identify ascii)
open FunctionNewComposition (read read_iff put put_iff)
variable {p : Script} {strict dynamic : Bool} {call : Hook} {h t : Store} {b : Binding}
  {i fn : ObjectId} {ids : Addresses} {tests ks : List Text} {k : Text}

open GlobalVisibility (lex parse approved evalSource decode collect precise_eval)

structure Runs (dynamic strict : Bool) (p : Script) : Prop where
  dynamicCode : p.frame.dynamic = dynamic
  supported : p.supported = true
  known : Known p.tests
  execution : ∀ ids fn call, ∃ t, EndsAt call p strict ids fn (.normal .undef) t

theorem runs_iff : Runs dynamic strict p ↔ GlobalVisibility.Runs dynamic strict p := by
  constructor
  · intro a
    refine ⟨a.dynamicCode,a.supported,a.known,fun ids fn =>
      ⟨GlobalVisibility.ordinary_start p strict ids fn,GlobalVisibility.initial p strict ids fn a.known,?_⟩⟩
    obtain ⟨_,ran⟩ := a.execution ids fn (fun _ _ _ h => (.typeError,h))
    exact ⟨_,(run_iff a.known).mp ran⟩
  · intro a
    refine ⟨a.dynamicCode,a.supported,a.known,?_⟩
    intro ids fn call
    obtain ⟨_,ran⟩ := (a.execution ids fn).2.2
    exact ⟨_,(run_iff a.known).mpr ran⟩

theorem approved_iff : approved dynamic p = true ↔ Runs dynamic strict p :=
  GlobalVisibility.approved_iff.trans runs_iff.symm

variable {source : String}

def Pass (dynamic strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs dynamic strict p

theorem pass_iff : Pass dynamic strict source ↔ GlobalVisibility.Pass dynamic strict source :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => runs_iff

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved dynamic p = true) (strict : Bool) :
    Pass dynamic strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass dynamic strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved dynamic p = true := by
  obtain ⟨ts,p,spell,read,run⟩ := ok
  exact ⟨ts,p,spell,read,approved_iff.mpr run⟩

theorem Pass.evaluated (ok : Pass true strict source) :
    ∃ ts p src inner, LexedWith lex strict source ts ∧ parse ts = some p ∧
      p.frame = .direct src ∧ evalSource ts = some src ∧ decode src = some inner ∧
      collect (.direct src) inner = some (p.loop,p.tests) ∧ Runs true strict p := by
  obtain ⟨ts,p,spell,read,run⟩ := ok
  obtain ⟨src,inner,frame,text,tokens,parsed⟩ := precise_eval read run.dynamicCode
  exact ⟨ts,p,src,inner,spell,read,frame,text,tokens,parsed,run⟩

end JsProof.Test262.GlobalVisibilityComposition
