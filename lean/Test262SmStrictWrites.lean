import Test262SmStrictWritesImage

/-!
Two evaluations per successful outer assertion. Both have independently decoded strictness, a fresh projection for the accessed data, the complete result and receiver image, the pinned equality or error predicate and its direct-eval interpretation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictWrites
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

def execute (q : Query) : Option (Outcome Unit V) := do
  let h ← build q.base
  member q h
  let out ← run q h
  matchesImage q h out
  pure out

theorem execution {q out} (ok : execute q = some out) :
    ∃ h, build q.base = some h ∧ member q h = some () ∧ Executes q h out ∧ Image q h out := by
  obtain ⟨h,init,ok⟩ := unpack ok
  obtain ⟨⟨⟩,valid,ok⟩ := unpack ok
  obtain ⟨actual,exec,ok⟩ := unpack ok
  obtain ⟨⟨⟩,checked,ok⟩ := unpack ok
  cases ok
  exact ⟨h,init,valid,run_iff.mp exec,image checked⟩

def model (e : Env) : Model Query Unit := ⟨SmStrictSyntax.analyze (shape e),Query.strict,execute⟩

def approved (p : Program) := SmStrictBehavior.checkAll (model p.env).probe p.rows
def Runs (p : Program) := Verified (model p.env).Checked p.rows

theorem approved_iff {p} : approved p = true ↔ Runs p :=
  Model.accepted

def Checked (e : Env) (r : Request) :=
  ∃ q h c t, SmStrictSyntax.Decoded (shape e) r.code q ∧ build q.base = some h ∧
    member q h = some () ∧ Executes q h (c,t) ∧ Image q h (c,t) ∧ r.goal.test c = true ∧
    ∀ s, SmStrictSyntax.Ready s → SmStrictBehavior.Delivered (model e) r c t s

theorem checked {e r} (hit : (model e).Checked r) : Checked e r := by
  obtain ⟨q,c,t,read,exec,verdict,delivered⟩ := hit
  obtain ⟨h,init,bound,executed,post⟩ := execution exec
  exact ⟨q,h,c,t,SmStrictSyntax.decoded_iff.mp read,init,bound,executed,post,verdict,delivered⟩

theorem effects {p r} (ok : Runs p) (seen : r ∈ p.rows) :
    Checked p.env r.tight ∧ Checked p.env r.loose := by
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

end JsProof.Test262.SmStrictWrites
