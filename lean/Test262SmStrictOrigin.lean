import Test262SmStrictOriginFrame

/-!
All helper calls check their successful or abrupt completion before the final independent comparison. Only the containing Script's mode selects the initial call receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictOrigin
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmStrictSyntax (Probe Request Row Shape Oracle analyze decoded_iff block)
open SmStrictLegacy (Sequence Admissible)
open EvalResult (Site)


def approved (m : Bool) (p : Program) :=
  SmStrictSyntax.checkAll oracle p.rows && (receiver m p).isSome

def Runs (m : Bool) (p : Program) :=
  SmStrictSyntax.Verified Checked p.rows ∧ ∃ y h, Preserved m p y h

theorem approved_iff {m p} : approved m p = true ↔ Runs m p := by
  rw [approved,Bool.and_eq_true,SmStrictSyntax.verified_iff correct]
  constructor
  · rintro ⟨syntaxOK,recv⟩
    cases h : receiver m p with
    | none => rw [h] at recv;cases recv
    | some pair =>
      obtain ⟨y,s⟩ := pair
      exact ⟨syntaxOK,_,_,receiver_iff.mp h⟩
  · rintro ⟨syntaxOK,y,h,ok⟩
    exact ⟨syntaxOK,by rw [receiver_iff.mpr ok];rfl⟩

theorem Runs.each {m p r} (ok : Runs m p) (seen : r ∈ SmStrictSyntax.requested p.rows) :
    Checked r := by
  obtain ⟨⟨_,_,steps⟩,_⟩ := ok
  exact steps.each _ seen

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs strict p

theorem verified {strict} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved strict p = true) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (loose : approved false p = true) (tight : approved true p = true) :
    ∀ m, Pass m (script m raw) := by
  intro m
  cases m
  · exact verified bind comment tokens parsed loose
  · exact verified bind comment tokens parsed tight

theorem Pass.replay {strict source} (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved strict p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmStrictOrigin
