import Test262SmStrictLastRun

/-!
Each eval gets a fresh no-flags RegExp literal. The program never executes the pattern or reads a host-dependent representation. The same initialized descriptor drives all strict and lenient observations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictLast
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmStrictBehavior (Row Request)
open Assign (lengthKey indexKey)

open SmStrictBehavior (Model Verified)
open Objects.Update (Operation)

open RegExpConstructor (raw complete)
open RegExpExec (lastKey)
open SmStrictWrites (Store calls props pureExpr deletion)

def model : Model Query Unit := ⟨read,Query.strict,fun q => perform q.strict q.action⟩

def approved := SmStrictBehavior.checkAll model.probe
def Runs := Verified model.Checked

theorem approved_iff {p} : approved p = true ↔ Runs p := Model.accepted

def Checked (r : Request) :=
  ∃ q, read r.code = some q ∧ RegExpSyntax.literal q.literal = some q.pattern ∧
    r.goal.test (result q.strict q.action).1 = true ∧
    ∀ s, SmStrictSyntax.Ready s → SmStrictBehavior.Delivered model r
      (result q.strict q.action).1 (result q.strict q.action).2 s

theorem checked {r} (ok : model.Checked r) : Checked r := by
  obtain ⟨q,c,t,source,exec,matched,delivered⟩ := ok
  obtain ⟨_,_,_,_,_,_,_,literal,_⟩ := parsed source
  have eq : result q.strict q.action = (c,t) :=
    Option.some.inj ((exact_result q.strict q.action).symm.trans exec)
  refine ⟨q,source,literal,?_,?_⟩
  · rw [eq];exact matched
  · rw [eq];exact delivered

theorem effects {p r} (ok : Runs p) (seen : r ∈ p) : Checked r.tight ∧ Checked r.loose := by
  obtain ⟨_,steps,_⟩ := ok.2
  obtain ⟨a,b⟩ := steps.each seen
  exact ⟨checked a,checked b⟩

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

end JsProof.Test262.SmStrictLast
