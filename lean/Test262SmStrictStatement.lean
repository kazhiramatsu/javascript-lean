import Test262SmStrictStatementEval

/-!
The parser gate for direct eval is sound for every incoming frame. The successful helper result only demands a normal completion. This fragment does not claim to execute unbraced loops.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictStatement
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open SmStrictSyntax (Shape Request Probe Decoded analyze mode prologue)

open SmStrictSyntax (Oracle Recognized compiled checkAll Verified)

def direct (q : Request) : Option Bool := do
  let .normally := q.test | none
  let f ← analyze shape q.code
  let .body _ _ ← asEval f | none
  pure true

def Returned (q : Request) :=
  q.test = .normally ∧ ∃ f m grouped v, Decoded shape q.code f ∧ f.Legal ∧
    asEval f = some (.body m grouped) ∧
    EvalResult.transfer (output m) = .normal v ∧ ∀ s, Completed q.code m grouped s

theorem admitted {f m grouped} (ok : asEval f = some (.body m grouped)) : f.Legal := by
  obtain ⟨outer,inner,p,k⟩ := f
  cases inner <;> cases p <;> cases k <;> cases ok <;> exact permitted_iff.mp rfl

theorem returned_iff {q} : direct q = some true ↔ Returned q := by
  constructor
  · intro ok
    obtain ⟨text,p⟩ := q
    cases p <;> try cases ok
    unfold direct at ok
    obtain ⟨f,read,tail⟩ := unpack ok
    have spelling := SmStrictSyntax.decoded_iff.mp read
    obtain ⟨result,hit,last⟩ := unpack tail
    cases result with
    | empty | syntaxError => cases last
    | body m grouped =>
      obtain ⟨v,answer⟩ := normal m
      exact ⟨rfl,f,m,grouped,v,spelling,admitted hit,hit,answer,completed spelling hit⟩
  · rintro ⟨e,f,m,g,_,spelling,_,hit,_⟩
    unfold direct
    rw [e]
    exact GeneratorMeta.repack (SmStrictSyntax.decoded_iff.mpr spelling)
      (GeneratorMeta.repack hit rfl)

def oracle : Oracle := fun q => if q.test.evaluates then direct q
  else compiled shape Form.invalid q

def Checked (q : Request) :=
  if q.test.evaluates then Returned q else Recognized shape Form.Legal q

theorem correct (q : Request) : oracle q = some true ↔ Checked q := by
  unfold oracle Checked
  split
  · exact returned_iff
  · exact SmStrictSyntax.recognized_iff legal_iff q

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

end JsProof.Test262.SmStrictStatement
