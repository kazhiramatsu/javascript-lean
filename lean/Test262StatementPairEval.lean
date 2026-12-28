import Test262StatementPairEvalRun

/-!
Both Script modes must perform a direct evaluation of the recovered source and succeed on the exact list of assertions. No search result or engine output is assumed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StatementPairEval
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Object ObjectId Descriptor)
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open ArrowBindings (Store Closure)
open AnnexProperty (allowed permit)
open Objects.TopLevel (Env)
open StatementPair (Frame Place Ran)
open ArrowBindings (property)
open EvalResult (Site Engine perform)

def Verified (strict : Bool) (p : Program) :=
  ∃ out, Finished strict p out

theorem verified_iff {strict p} :
    (execute strict p).isSome = true ↔ Verified strict p := by
  constructor
  · intro h
    cases ok : execute strict p with
    | none => rw [ok] at h; cases h
    | some r =>
      exact ⟨r,execute_iff.mp ok⟩
  · rintro ⟨out,h⟩
    rw [execute_iff.mpr h]
    rfl

def check (p : Program) :=
  (execute false p).isSome && (execute true p).isSome

def Effects (p : Program) := ∀ strict, Verified strict p

theorem check_iff (p : Program) : check p = true ↔ Effects p := by
  rw [check,Bool.and_eq_true,verified_iff,verified_iff]
  exact ⟨fun h b => by cases b <;> first | exact h.1 | exact h.2,fun h => ⟨h false,h true⟩⟩

def Pass (caller : Bool) (src : String) :=
  ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ Effects p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff p).mp ok⟩

theorem replay {caller src} (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,ok⟩ := ok
  exact ⟨ts,p,tokens,parsed,(check_iff p).mpr ok⟩





theorem Pass.behavior {caller src} (ok : Pass caller src) :
    ∃ ts p out, LexedWith lex caller src ts ∧ parse ts = some p ∧
      Finished caller p out ∧ execute caller p = some out ∧
      (∀ other, Finished caller p other → other = out) := by
  obtain ⟨ts,p,x,y,checked⟩ := ok
  obtain ⟨out,run⟩ := checked caller
  exact ⟨ts,p,out,x,y,run,execute_iff.mpr run,
    fun _ other => Option.some.inj ((execute_iff.mpr other).symm.trans (execute_iff.mpr run))⟩

end JsProof.Test262.StatementPairEval
