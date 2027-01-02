import FlowClassRegExpUnicodeLive

/-! One VM program per cursor call, parameterized by edition.
    Method lookup precedes string conversion and the code-point
    scan. Abrupt results skip all pending continuation actions. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpUnicodeExec.ExecFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World getter wrapperPrototype)
open StringScripts.StringFlow (Code V fire fires allocate)
open Values (Text Datum)
open RegExpMatch.AccessFlow (load load_effect path_effect resolves)
open RegExpCursor (Context)
open RegExpUnicode (Edition)
variable {h t : World} {i : ObjectId} {book : Edition} {c : Context} {s : Text}

open RegExpSteps (ops)
open RegExpCursor.CursorFlow (methods models)
open Flow.PatternActions (text text_iff unicode unicode_iff)
open Flow.ObjectEffect (next chain)

def exec (book : Edition) (c : Context) (s : Text) : Code Result :=
  next (text methods.conversion ops.strings (primitive s))
    (unicode book methods ops c.code c.id)

theorem exec_iff (book c s) : Flow.Effect.Implements machine (exec book c s)
    (fun h => call book c h s) := by
  exact chain (text_iff (ops:=ops.strings) models.conversion (primitive s))
    (fun a => unicode_iff models book c.code c.id a)

def invokePlan (book : Edition) (c : Context) (s : Text) : Code Result :=
  (RegExpMatch.AccessFlow.check (method c)).bind fun _ => exec book c s

theorem invoke_iff {out} :
    Runs machine (invokePlan book c s) h out t ↔ Invoked book c h s (out,t) := by
  rw [invokePlan,Runs.bind_iff,Invoked,← RegExpMatch.AccessFlow.checked,← call_iff]
  constructor
  · rintro ⟨_,_,lookup,ran⟩
    obtain ⟨read,rfl⟩ := (RegExpMatch.AccessFlow.check_effect ..).run.mp lookup
    exact ⟨read,(exec_iff ..).mp ran⟩
  rintro ⟨read,ran⟩
  exact ⟨_,_,(RegExpMatch.AccessFlow.check_effect ..).run.mpr ⟨read,rfl⟩,(exec_iff ..).mpr ran⟩

def row (book : Edition) (c : Context) (s : Text) (gs : List Goal) : Code Unit :=
  (invokePlan book c s).bind fun out => inspectAll c.id out gs

theorem row_iff {gs} : Runs machine (row book c s gs) h () t ↔
    ∃ out, Invoked book c h s (out,t) ∧ ∀ g ∈ gs, Observed c.id t out g := by
  rw [row,Runs.bind_iff]
  constructor
  · rintro ⟨out,_,first,last⟩
    have ok := invoke_iff.mp first
    obtain ⟨checked,rfl⟩ := (checked_all ok.2).mp last
    exact ⟨out,ok,checked⟩
  rintro ⟨out,seen,checked⟩
  exact ⟨_,_,invoke_iff.mpr seen,(checked_all seen.2).mpr ⟨checked,rfl⟩⟩

end JsProof.Test262.RegExpUnicodeExec.ExecFlow
