import Test262SmStrictLegacyMode

/-!
The legality of the inner literals is computed after parsing the complete FunctionBody, independently of the test Script's mode.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictLegacy
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)
open SmStrictSyntax (Request Probe)
open StringLegacy (decode digits Digits)

abbrev lex := SmGeneratorSyntax.lex
abbrev Program := SmStrictSyntax.Program
abbrev parse := SmStrictSyntax.parse
open SmStrictSyntax (Oracle Verified block identity)

def oracle : Oracle := fun q => do
  guard (!q.test.evaluates)
  let code ← inner (block q.code)
  pure (code.invalid false == q.test.detects)

def Checked (q : Request) :=
  q.test.evaluates = false ∧
  DynamicFunction.Prepared identity identity () [q.code] (.ok ⟨[],q.code⟩,()) ∧
  ∃ s, Decoded (block q.code) s ∧ (Admissible (s.mode false) s ↔ q.test.detects = false)

theorem valid_iff (s : Sequence) :
    s.invalid false = false ↔ Admissible (s.mode false) s := by
  rw [Sequence.invalid,Bool.not_eq_false',legal_iff]

theorem correct (q : Request) : oracle q = some true ↔ Checked q := by
  constructor
  · intro hit
    obtain ⟨_,ok,hit⟩ := unpack hit
    obtain ⟨s,parsed,test⟩ := unpack hit
    have e := SmStrictSyntax.bool_iff.mp test
    exact ⟨(Bool.not_eq_true' _).mp (guarded ok),SmStrictSyntax.prepared _,s,
      decoded_iff.mp parsed,by rw [← valid_iff s,e]⟩
  · rintro ⟨gate,_,s,parsed,e⟩
    rw [← valid_iff s] at e
    have eq : s.invalid false = q.test.detects := by
      cases h : s.invalid false <;> cases k : q.test.detects <;> rw [h,k] at e <;> first
      | rfl | exact Bool.noConfusion (e.mp rfl) | exact Bool.noConfusion (e.mpr rfl)
    exact GeneratorMeta.repack
      (show guard ((!q.test.evaluates) = true) = some () from by rw [gate];rfl)
      (GeneratorMeta.repack (decoded_iff.mpr parsed) (SmStrictSyntax.bool_iff.mpr eq))

def approved := SmStrictSyntax.checkAll oracle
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

end JsProof.Test262.SmStrictLegacy
