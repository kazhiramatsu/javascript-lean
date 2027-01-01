import JModelFiles
import FlowClassParamFile
import FlowClassParamHolder
import FlowAsyncThenableFile
import FlowTemporalZoneFile

/-!
Default parameters use a declarative scanner. Recover an exact finite
scan before composing it with the same parser and parameter machine.
The existence of the bound follows from the original derivation.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem finite_scan {cs ts web line} (h : Runtime.Lex.Scanned web line cs ts) :
    ∃ n, Runtime.Lex.scan web n line cs = some ts := by
  induction h with
  | done => exact ⟨1,rfl⟩
  | next read _ ih =>
    obtain ⟨n,run⟩ := ih
    refine ⟨n+1,?_⟩
    rw [Runtime.Lex.scan,read]
    dsimp only [Option.bind,Bind.bind]
    rw [run]
    rfl

def paramLexer (n : Nat) (body : String) : JsProof.Result Runtime.Tokens :=
  match Runtime.Lex.scan false n false (bytes body) with
  | none => reject "syntax" "parameter token"
  | some ts => .ok ts

theorem lex_iff {ts : Runtime.Tokens} :
    (∃ n, LexedWith (paramLexer n) mode src ts) ↔
      ∃ h b, src = script mode (h ++ b) ∧ headerOK h = true ∧
        Runtime.Lex.Scanned false false (bytes b) ts := by
  constructor
  · rintro ⟨n,h,b,eq,head,lex⟩
    unfold paramLexer at lex
    cases a : Runtime.Lex.scan false n false (bytes b) with
    | none => rw [a] at lex; cases lex
    | some _ => rw [a] at lex; cases lex; exact ⟨h,b,eq,head,Runtime.Lex.scan_sound a⟩
  · rintro ⟨h,b,eq,head,scan⟩
    obtain ⟨n,ok⟩ := finite_scan scan
    exact ⟨n,h,b,eq,head,by rw [paramLexer,ok]⟩

theorem parameter_defaults :
    Defaults.Pass mode src ↔
      ∃ n, Accepted sys s (paramLexer n) Defaults.parse mode src
        (fun p => p.globalNames.Nodup ∧ (p.params.map Defaults.Formal.name).Nodup ∧
          p.post ≠ [] ∧ ∃ es t, Defaults.ParameterFlow.Traced p es t) := by
  rw [← Defaults.ParameterFlow.pass_iff]
  constructor
  · rintro ⟨h,b,ts,p,eq,head,scan,parsed,run⟩
    obtain ⟨n,lex⟩ := (lex_iff (ts := ts)).mpr ⟨h,b,eq,head,scan⟩
    exact ⟨n,accepted_iff.mpr ⟨ts,p,lex,parsed,run⟩⟩
  · rintro ⟨n,ok⟩
    obtain ⟨ts,p,lex,parsed,run⟩ := accepted_iff.mp ok
    obtain ⟨h,b,eq,head,scan⟩ := lex_iff.mp ⟨n,lex⟩
    exact ⟨h,b,ts,p,eq,head,scan,parsed,run⟩

theorem object_defaults :
    ObjectDefaults.Pass mode src ↔
      Accepted sys s ObjectDefaults.lexAll ObjectDefaults.parse mode src
        (fun p => p.valid = true ∧ ∃ es t, ObjectDefaults.HolderFlow.Traced p es t) := by
  rw [accepted_iff, ← ObjectDefaults.HolderFlow.pass_iff]
  rfl

theorem async_thenable {helpers} :
    AsyncThenable.Pass helpers mode src ↔
      Accepted sys s AsyncThenable.lexAll (AsyncThenable.parse helpers) mode src
        (fun p => ∃ t, AsyncThenableComposition.Trace p t) := by
  rw [← AsyncThenableComposition.pass_iff]
  exact execution

theorem temporal_zone :
    TemporalZone.Pass mode src ↔
      Accepted sys s TemporalZone.lexAll TemporalZone.parse mode src
        (TemporalZoneComposition.File mode) := by
  rw [accepted_iff, ← TemporalZoneComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
