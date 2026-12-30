import Test262SmStrictSyntaxCompile

/-!
The fragment covers assignment and prefix/postfix updates, declarations, and bindings at catch and for-in sites. Every helper compiles the actual argument under FunctionBody with the correct prefix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictSyntax
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

abbrev lex := SmGeneratorSyntax.lex
abbrev scheme := SmGeneratorSyntax.scheme
abbrev piece := SmGeneratorSyntax.piece

structure Rule where
  strict : Bool
  target : Target

def instanceOf : Shape Rule := fun strict ts => do
  let (x,[]) ← readTarget ts | none
  pure ⟨strict,x⟩

def Rule.permitted (x : Rule) := x.target.Legal x.strict
def Rule.invalid (x : Rule) := x.target.rejected x.strict

theorem invalid_iff (x : Rule) : x.invalid = false ↔ x.permitted := by
  have k := x.target.rejected_iff x.strict
  rw [x.target.legal_iff] at k
  unfold Rule.invalid Rule.permitted
  rw [x.target.legal_iff]
  generalize h : x.target.rejected x.strict = fail at *
  generalize e : x.strict = b at *
  cases fail <;> cases b <;> first | exact Iff.rfl | simp only [Bool.false_eq_true,
    Bool.true_eq_false, not_false_eq_true, not_true_eq_false, iff_false, iff_true] at k
  all_goals first | contradiction | decide

def approved := checkAll (compiled instanceOf Rule.invalid)
def Runs := Verified (Recognized instanceOf Rule.permitted)

theorem approved_iff {p : Program} : approved p = true ↔ Runs p :=
  verified_iff (recognized_iff invalid_iff)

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


theorem Pass.requests {strict source} (ok : Pass strict source) :
    ∃ ts p t, LexedWith lex strict source ts ∧ parse ts = some p ∧ p ≠ [] ∧
      Steps (Recognized instanceOf Rule.permitted) (requested p) initial t ∧
      t.nodes.length = initial.nodes.length + count (requested p) ∧
      (∀ q ∈ requested p, ∃ a, Decoded instanceOf (block q.code) a ∧
        (a.strict = false ↔ q.test.detects = false)) := by
  obtain ⟨ts,p,lexed,seen,ne,t,run⟩ := ok
  refine ⟨ts,p,t,lexed,seen,ne,run,run.post.1,?_⟩
  intro q hit
  obtain ⟨_,_,a,parsed,cmp⟩ := run.each q hit
  exact ⟨a,parsed,(a.target.legal_iff a.strict).symm.trans cmp⟩

end JsProof.Test262.SmStrictSyntax
