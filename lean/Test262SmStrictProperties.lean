import Test262SmStrictPropertiesRead

/-!
All fields are parsed as a parenthesized object expression. Nothing invokes the generated functions. The same duplicate rule covers strict and non-strict code. An unknown token, an unevaluated helper mismatch or an unsupported decimal is never counted as an expected SyntaxError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictProperties
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open Values (Number)
open SmStrictSyntax (Request Probe)

open SmStrictSyntax (Oracle Verified prepared identity checkAll)
open GeneratorMeta (repack)

def oracle : Oracle := fun q => do
  guard (!q.test.evaluates)
  let xs ← analyze q.code
  guard (safe xs)
  pure (repeated xs == q.test.detects)

def Checked (q : Request) :=
  q.test.evaluates = false ∧
  DynamicFunction.Prepared identity identity () [q.code] (.ok ⟨[],q.code⟩,()) ∧
  ∃ xs, Parsed q.code xs ∧ Safe xs ∧ (Duplicate xs ↔ q.test.detects = true)

theorem correct (q : Request) : oracle q = some true ↔ Checked q := by
  constructor
  · intro ok
    obtain ⟨_,first,ok⟩ := unpack ok
    obtain ⟨xs,source,ok⟩ := unpack ok
    obtain ⟨_,bounded,last⟩ := unpack ok
    have same : repeated xs = q.test.detects := SmStrictSyntax.bool_iff.mp last
    exact ⟨(Bool.not_eq_true' _).mp (guarded first),prepared _,xs,analyzed.mp source,
      safe_iff.mp (guarded bounded),by rw [← repeated_iff,same]⟩
  · rintro ⟨prior,_,xs,source,bounded,iff⟩
    have same : repeated xs = q.test.detects := by
      rw [← repeated_iff] at iff
      exact Bool.eq_iff_iff.mpr iff
    refine repack (x:=()) ?_ (repack (analyzed.mpr source)
      (repack (x:=()) ?_ (SmStrictSyntax.bool_iff.mpr same)))
    · rw [prior];rfl
    · rw [safe_iff.mpr bounded];rfl

def approved := checkAll oracle
def Runs := Verified Checked

theorem approved_iff {p : Program} : approved p = true ↔ Runs p :=
  SmStrictSyntax.verified_iff correct

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmStrictProperties
