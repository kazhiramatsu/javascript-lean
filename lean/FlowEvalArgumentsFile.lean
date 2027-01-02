import FlowEvalArgumentsObserve

/-!
Complete source connection for direct eval, including the spread case
tracked separately as an engine disagreement. The spelling, nearest
binding, exact cursor counts and last heap are retained in both modes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalArgumentsComposition
open Flow.Linear
open AnnexEvalComposition (Trace then_iff bind_iff done_iff unique)
open Values (Text)
open GeneratorMeta (V num)
open Objects.CallSequence (Argument)
open EvalArguments (Answer)
variable {S P : Type} {s t u : Objects.Heap S} {pre vs : List V}
  {args tail : List (Argument S)} {out : Objects.Completion (List V)}
  {strings strict : Bool}
open EvalArguments (Frame Store Inputs text cursorOps stepped)
variable {h w z : Store} {p : EvalArguments.Program} {a : Inputs}

open EvalArguments (start lex parse check succeeds decoded completedWorld)

def Runs (strict : Bool) (p : EvalArguments.Program) (z : Store) :=
  Trace (run strict p) (start strict p.env) () z

theorem scopeVerified {outer inner want after count}
    (ran : Runs strict (.scope a outer inner want after count) z) :
    ∃ n, decoded a.first n ∧ z = completedWorld strict a outer inner n ∧
      num n = num want ∧ outer = after ∧ count = a.stream.length + 1 ∧
      z.extra.reads = a.stream.length :=
  EvalArguments.scopeVerified (run_iff.mp ran)

theorem same_position (strict : Bool) (outer inner x : Text) (want count : Nat) (after : Text) :
    Runs strict (.scope (.leading x) outer inner want after count) z ↔
      Runs strict (.scope (.trailing x) outer inner want after count) z := by
  rw [Runs,Runs,Trace,Trace,store_trace,store_trace,run,run,store_bind,store_bind,
    invoke_eq,invoke_eq,EvalArguments.leading_eq_trailing]
  cases EvalArguments.invoke strict (.scope (.trailing x) outer inner want after count) with
  | none => rfl
  | some pair =>
    obtain ⟨result,h⟩ := pair
    cases result with
    | evaluated c => cases c <;> rfl
    | typeError => rfl

def Pass (strict : Bool) (src : String) :=
  ∃ ts p last, LexedWith lex strict src ts ∧ parse ts = some p ∧ Runs strict p last

theorem succeeds_iff : succeeds strict p = true ↔ ∃ last, Runs strict p last := by
  rw [EvalArguments.succeeds_iff]
  exact exists_congr fun _ => run_iff.symm

theorem check_iff (p) : check p = true ↔ ∀ strict, ∃ last, Runs strict p last := by
  rw [EvalArguments.check_iff]
  exact forall_congr' fun _ => exists_congr fun _ => run_iff.symm

theorem pass_iff {src} : Pass strict src ↔ EvalArguments.Pass strict src :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => run_iff

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) := by
  obtain ⟨last,ran⟩ := (check_iff p).mp ok strict
  exact ⟨ts,p,last,lexedWith lex bind comment tokens strict,parsed,ran⟩

theorem replay {src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ succeeds strict p = true := by
  obtain ⟨ts,p,last,tokens,parsed,ran⟩ := ok
  exact ⟨ts,p,tokens,parsed,succeeds_iff.mpr ⟨last,ran⟩⟩

end JsProof.Test262.EvalArgumentsComposition
