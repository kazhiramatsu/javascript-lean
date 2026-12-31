import Test262IntlTemporalEra

/-!
Separate the requested pattern fields from observable interval text.
A best-fit formatter is an implementation parameter. The first block
proves a mismatch based on the observed text without selecting a cause.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalEraDifference
open Values (Text Number)
open Objects


open Intl.TemporalEra
open Intl.Options (ascii)
open IntlTemporalEra

theorem flags :
    solve .instant = some ⟨[.year,.month,.day,.hour,.minute,.second,.era],none⟩ ∧
    solve (.plain .date) = some ⟨[.era,.year,.month,.day],none⟩ := ⟨rfl,rfl⟩

theorem projected :
    solve .instant ≠ some request ∧ solve (.plain .date) ≠ some request := by
  rw [flags.1,flags.2]
  constructor <;> intro bad <;> cases bad

theorem era_not_date : ¬ starts (ascii "A") (ascii "1/1/1970 A") := by
  have no : Strings.Search.answer (ascii "A") (ascii "1/1/1970 A") .nan .startsWith =
      .flag false := by kernel_rfl
  intro h
  rw [starts,no] at h
  cases h

theorem incompatible :
    ¬ ∃ date rest : List Intl.DatePlain.Entry, Intl.DatePlain.render date = ascii "1/1/1970 A" ∧
      Intl.DatePlain.render (date ++ rest) = ascii "A" := by
  rintro ⟨date,rest,a,b⟩
  have yes := extendsDate date rest
  rw [a,b] at yes
  exact era_not_date yes

structure FirstFailure (p : IntlTemporalEra.Program) : Prop where
  text : p.form.parts = false
  first : p.assertions.head? = some (.begins (ascii "11"))
  message : IntlTemporalEra.message (.plain .date) = ascii "formatting a PlainDate should work"
  checked : Strings.Search.answer (ascii "A") (ascii "11") .nan .startsWith = .flag false
  excluded : ∀ tail, Intl.DatePlain.render (start .date :: tail) ≠ ascii "A"

def verifyFor (parts : Bool) (p : IntlTemporalEra.Program) :=
  IntlTemporalEra.verify p && decide (p.form.parts = parts)

theorem firstFailure {p} (ok : verifyFor false p = true) : FirstFailure p := by
  rw [verifyFor,Bool.and_eq_true,decide_eq_true_eq,IntlTemporalEra.verify,
      decide_eq_true_eq] at ok
  have raw : Strings.Search.answer (ascii "A") (ascii "11") .nan .startsWith = .flag false :=
    by kernel_rfl
  refine ⟨ok.2,?_,by kernel_rfl,raw,?_⟩
  · rw [ok.1]
    change some (expected p.form (.plain .date)) = _
    unfold expected
    rw [ok.2]
    rfl
  · intro tail bad
    have yes := clock .date tail
    rw [bad,starts] at yes
    change Strings.Search.answer (ascii "A") (ascii "11") .nan .startsWith = .flag true at yes
    rw [raw] at yes
    cases yes

def Certified (parts : Bool) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.form.parts = parts ∧
    Passed p ∧ (parts = false → FirstFailure p)

theorem passFor {parts : Bool} {src header body : String} {ts : IntlTemporalEra.Tokens} {p : IntlTemporalEra.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verifyFor parts p = true) (mode : Bool) : Certified parts mode (script mode src) := by
  obtain ⟨done₁,done₂⟩ := Bool.and_eq_true_iff.mp done
  refine ⟨_,_,lexedWith lexAll bind comment lex mode,read,of_decide_eq_true done₂,verified done₁,?_⟩
  intro no
  rw [no] at done
  exact firstFailure done

end JsProof.Test262.IntlTemporalEraDifference
