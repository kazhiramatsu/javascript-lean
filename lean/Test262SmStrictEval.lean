import Test262SmStrictEvalDirect

/-!
Strict-shell returns invokes direct eval in its own initially non-strict predicate. The caller's Script mode cannot change the lexically defined helper. Every row must pass the prefixed and unprefixed probe in order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictEval
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmStrictBehavior (Row Request Model Verified)
open SmStrictSyntax (Shape Decoded analyze mode decoded_iff)
open EvalCells (Store)
open Objects.Compound


def model : Model Query EvalCells.Memory := ⟨analyze outer, Query.outer, execute⟩

def approved (rs : Program) := SmStrictBehavior.checkAll model.probe rs
def Runs (rs : Program) := Verified model.Checked rs

theorem approved_iff {p} : approved p = true ↔ Runs p := Model.accepted

structure Observation (r : Request) (q : Query) (p : Inner) (s : Store) : Prop where
  source : Decoded outer r.code q
  nestedCall : Meaning q p s
  compared : r.goal.test (.normal (answer q p)) = true
  delivered : ∀ w, SmStrictSyntax.Ready w →
    SmStrictBehavior.Delivered model r (.normal (answer q p)) s.heap w

theorem observed {r} (ok : model.Checked r) : ∃ q p s, Observation r q p s := by
  obtain ⟨q,c,h,read,hit,pass,deliver⟩ := ok
  obtain ⟨p,s,meaning,rfl,rfl⟩ := execute_iff.mp hit
  exact ⟨q,p,s,decoded_iff.mp read,meaning,pass,deliver⟩

theorem Runs.each {rs r} (ok : Runs rs) (seen : r ∈ rs) :
    (∃ q p s, Observation r.tight q p s) ∧ (∃ q p s, Observation r.loose q p s) := by
  obtain ⟨_,_,steps,_⟩ := ok
  obtain ⟨a,b⟩ := steps.each seen
  exact ⟨observed a, observed b⟩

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

end JsProof.Test262.SmStrictEval
