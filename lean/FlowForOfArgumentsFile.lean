import FlowForOfArgumentsRun
import Test262ForOfArguments

/-!
The outer Script is always sloppy. The parsed function controls whether
formals share storage with argument indices. Successful reports contain
the full history of paired observations and the residual arguments
object with its unchanged length.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfArgumentsComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ForOf.Arguments (Atom Binding Triple Frame Call Visit lookup write num twice doubleAt)
open Objects.Assign (indexKey)
variable {p : Program} {c : Call} {s t : Frame} {v : Visit} {xs : List Visit} {n i : Nat}
open ForOf.Arguments (Visited History)

open ForOf.Arguments (lex read check Proven)
variable {source : String}

def confirm : List Visit → Code Frame Unit
  | [] => .done ()
  | item::items => require (item.value = item.rhs) (confirm items)

theorem confirm_iff :
    Trace (confirm xs) s () t ↔ (∀ item ∈ xs, item.value = item.rhs) ∧ s = t := by
  induction xs with
  | nil =>
    rw [confirm,done_iff]
    exact and_congr ⟨(fun _ _ h => nomatch h),fun _ => rfl⟩ Iff.rfl
  | cons v vs ih =>
    unfold Trace at ih
    rw [confirm,Trace,Flow.VM.execution_iff,require_iff,← Flow.VM.execution_iff,ih]
    constructor
    · rintro ⟨first,rest,rfl⟩
      refine ⟨?_,rfl⟩
      intro x mem
      cases mem with
      | head => exact first
      | tail _ more => exact rest x more
    · rintro ⟨each,rfl⟩
      exact ⟨each _ (.head _),fun _ m => each _ (.tail _ m),rfl⟩

def scriptBody (p : Program) : Code Frame Unit :=
  (execute p).bind fun visits =>
    (confirm visits).bind fun _ => require (visits.length = p.count) (.done ())

theorem body_iff :
    Trace (scriptBody p) p.begin () t ↔
    ∃ xs, History p xs t ∧ (∀ v ∈ xs, v.value = v.rhs) ∧ xs.length = p.count := by
  rw [scriptBody,bind_iff]
  apply exists_congr
  intro ys
  constructor
  · rintro ⟨_,ran,more⟩
    obtain ⟨_,seen,last⟩ := then_iff.mp more
    obtain ⟨same,rfl⟩ := confirm_iff.mp seen
    obtain ⟨count,done⟩ := require_iff.mp (Flow.VM.execution_iff.mp last)
    cases done
    exact ⟨history_iff.mp ran,same,count⟩
  · rintro ⟨h,same,count⟩
    exact ⟨_,history_iff.mpr h,then_iff.mpr ⟨_,confirm_iff.mpr ⟨same,rfl⟩,
      Flow.VM.execution_iff.mpr (require_iff.mpr ⟨count,.done⟩)⟩⟩

def Observed (p : Program) := ∃ t, Trace (scriptBody p) p.begin () t

theorem observed_iff : Observed p ↔ Proven p := by
  constructor
  · rintro ⟨t,tr⟩
    obtain ⟨ys,ok⟩ := body_iff.mp tr
    exact ⟨ys,t,ok⟩
  · rintro ⟨ys,t,ok⟩
    exact ⟨t,body_iff.mpr ⟨ys,ok⟩⟩

theorem check_iff : check p = true ↔ Observed p :=
  ForOf.Arguments.check_iff.trans observed_iff.symm

def Pass (source : String) :=
  ∃ ts p, LexedWith lex false source ts ∧ read ts = some p ∧ Observed p

theorem pass_iff : Pass source ↔ ForOf.Arguments.Pass source :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl observed_iff)

theorem pass {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read ts = some p)
    (ok : check p = true) : Pass (script false raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens false,parsed,check_iff.mp ok⟩

theorem replay (ok : Pass source) :
    ∃ ts p xs t, LexedWith lex false source ts ∧ read ts = some p ∧ check p = true ∧
      Trace (execute p) p.begin xs t ∧ (∀ v ∈ xs, v.value = v.rhs) ∧
      p.invocation.actuals.length = p.count ∧ xs.length = p.count ∧ t.Length p.count := by
  obtain ⟨ts,p,xs,t,tokens,parsed,chk,history,same,rest⟩ :=
    ForOf.Arguments.replay (pass_iff.mp ok)
  exact ⟨ts,p,xs,t,tokens,parsed,chk,history_iff.mpr history,same,rest⟩

end JsProof.Test262.ForOfArgumentsComposition
