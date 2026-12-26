import TestNegativeImportRead

/-! A rejection has to carry a complete source decomposition and a
specific violation. Neither failure to tokenize nor failure to understand
the enclosing statements counts as a syntax error. -/
namespace JsProof.Test262.Negative.Imports

def inspect (strict : Bool) (text : String) : Option Site :=
  Header.inspect recognize strict text

def check (strict : Bool) (text : String) : Option Reason :=
  (inspect strict text).bind (violation strict)

def rejects (strict : Bool) (text : String) : Bool := (check strict text).isSome

abbrev Isolated := Header.Isolated recognize

def SyntaxError (strict : Bool) (text : String) : Prop :=
  ∃ site, Isolated strict text site ∧ ¬ Permitted strict site

theorem explains {strict text why} :
    check strict text = some why ↔
      ∃ site, Isolated strict text site ∧ violation strict site = some why := by
  unfold check inspect
  constructor
  · intro observed
    cases extracted : Header.inspect recognize strict text with
    | none => rw [extracted] at observed; cases observed
    | some p =>
      rw [extracted] at observed
      exact ⟨p,Header.inspect_iff.mp extracted,observed⟩
  · rintro ⟨p,parsed,failure⟩
    rw [Header.inspect_iff.mpr parsed]
    exact failure

theorem diagnosis {strict text why} (h : check strict text = some why) :
    ∃ pre body ts site, bytes (effective strict text) = pre ++ body ∧
      Header.source strict text = some body ∧ Scanned body ts ∧
      isolate ts = some site ∧ violation strict site = some why := by
  obtain ⟨site,⟨pre,body,bound,lex,read⟩,failed⟩ := explains.mp h
  obtain ⟨ts,scan,focus⟩ := recognize_scanned read
  exact ⟨pre,body,ts,site,bound,lex,scan,focus,failed⟩

theorem sound {strict text why} (h : check strict text = some why) : SyntaxError strict text := by
  obtain ⟨site,isolated,failed⟩ := explains.mp h
  refine ⟨site,isolated,?_⟩
  intro ok
  rw [violation_iff.mpr ok] at failed
  cases failed

theorem rejects_sound {strict text} (h : rejects strict text = true) : SyntaxError strict text := by
  unfold rejects at h
  cases found : check strict text with
  | none => rw [found] at h; cases h
  | some _ => exact sound found

theorem rejects_iff {strict text} : rejects strict text = true ↔ SyntaxError strict text := by
  refine ⟨rejects_sound,?_⟩
  rintro ⟨p,seen,bad⟩
  cases result : violation strict p with
  | none => exact False.elim (bad (violation_iff.mp result))
  | some why =>
    unfold rejects
    rw [explains.mpr ⟨p,seen,result⟩]
    rfl

theorem control {strict text site} (seen : inspect strict text = some site)
    (ok : Permitted strict site) : ¬ SyntaxError strict text := by
  intro bad
  have h := rejects_iff.mpr bad
  unfold rejects check at h
  rw [seen] at h
  change (violation strict site).isSome = true at h
  rw [violation_iff.mpr ok] at h
  cases h

theorem SyntaxError.excludes {strict text} (bad : SyntaxError strict text)
    (Script : Bool → String → Prop)
    (necessary : ∀ s t p, Script s t → Isolated s t p → Permitted s p) :
    ¬ Script strict text := by
  obtain ⟨p,isolated,impossible⟩ := bad
  exact fun ok => impossible (necessary strict text p ok isolated)

theorem SyntaxError.strict {text} (raw : SyntaxError false text) : SyntaxError true text := by
  obtain ⟨p,isolated,bad⟩ := raw
  exact ⟨p,isolated.strict,fun ok => bad ok.sloppy⟩

theorem rejects_both {text} (h : rejects false text = true) :
    SyntaxError false text ∧ SyntaxError true text := by
  have bad := rejects_sound h
  exact ⟨bad,bad.strict⟩

end JsProof.Test262.Negative.Imports
