import Test262ReferenceDeleteRead

/-!
For every admitted source the actual execution is determined by its syntactic form alone. An incorrect deletion assertion or a mismatched post-deletion type cannot pass.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferenceDelete
open Values (Text)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects
open Objects.Compound
open WithEval (globalScope)
open AnnexProperty (allowed permit)

def valid (p : Program) (report : Report) : Bool :=
  decide (report.deleted = p.deleted ∧ report.last = p.post)

def succeeds (strict : Bool) (p : Program) : Bool :=
  match execute strict p.form with
  | some report => valid p report
  | none => false

def check (p : Program) := succeeds false p && succeeds true p
def single (p : Program) := p.form.sloppy && succeeds false p

def Passed (strict : Bool) (p : Program) : Prop :=
  ∃ r, execute strict p.form = some r ∧ r = expected p.form ∧
    r.deleted = p.deleted ∧ r.last = p.post

theorem succeeds_iff : succeeds strict p = true ↔ Passed strict p := by
  unfold succeeds
  cases ran : execute strict p.form with
  | none =>
    constructor
    · intro ok
      cases ok
    · rintro ⟨_,ok,_⟩
      rw [ran] at ok
      cases ok
  | some r =>
    have mode : p.form.sloppy = false ∨ strict = false := by
      cases flag : p.form.sloppy with
      | false => exact .inl rfl
      | true =>
        cases strict with
        | false => exact .inr rfl
        | true => rw [invalid p.form flag] at ran; cases ran
    constructor
    · intro ok
      exact ⟨r,ran,Option.some.inj (ran.symm.trans (performed _ _ mode)),of_decide_eq_true ok⟩
    · rintro ⟨_,ok,_,deleted,last⟩
      cases Option.some.inj (ok.symm.trans ran)
      exact decide_eq_true ⟨deleted,last⟩

theorem alias_only {bound b post strict} (ok : Passed strict ⟨.alias bound,b,post⟩) :
    strict = false ∧ b = (!bound) ∧ post = (if bound then object else undef) := by
  obtain ⟨_,ran,rfl,deleted,last⟩ := ok
  cases strict with
  | true => cases ran
  | false => exact ⟨rfl,deleted.symm,last.symm⟩

def Pass (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ Read.script ts = some (p,[]) ∧ Passed strict p

theorem pass {raw header body : String} {ts p strict}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ran : succeeds strict p = true) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parse_iff.mp parsed,succeeds_iff.mp ran⟩

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ran : check p = true) (strict) : Pass strict (script strict raw) := by
  apply pass bind comment tokens parsed
  cases strict
  · exact (Bool.and_eq_true_iff.mp ran).1
  · exact (Bool.and_eq_true_iff.mp ran).2

theorem pass_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ran : single p = true) : Pass false (script false raw) :=
  pass bind comment tokens parsed (Bool.and_eq_true_iff.mp ran).2

theorem replay (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ succeeds strict p = true := by
  obtain ⟨ts,p,seen,read,ok⟩ := ok
  exact ⟨ts,p,seen,parse_iff.mpr read,succeeds_iff.mpr ok⟩

end JsProof.Test262.ReferenceDelete
