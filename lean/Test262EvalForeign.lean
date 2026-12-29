import Test262EvalForeignEffects

/-!
The closed caller must be non-strict, and its actual observation must equal the value from its own realm. The nested declaration and full cross-realm semantics are reconstructed from the checker result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalForeign
open Values (Text)
open GeneratorMeta (V key ascii num unpack repack)
open Objects.Compound
open FunctionNew.Read (Reader)
open AsyncFromSync (take textToken)
open EvalResult (Site Engine)
open EvalCells (Store root top localId localFrame inside readValue read_iff_value)
open EvalOtherRealm (Realm Realms evalId otherRef otherEvalRef fresh reference)
open AnnexProperty (allowed permit)

def check (p : Program) := (inner p.code).isSome && decide (p.outer = p.expected)

def Effects (p : Program) :=
  ∃ remote, inner p.code = some remote ∧ AnnexConflict.Decoded Read.body [p.code] remote ∧
    Imported p.outer ∧ Evaluated p.outer p.code remote false ∧
    Observed p.outer remote p.expected

theorem check_iff (p : Program) : check p = true ↔ Effects p := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨yes,same⟩
    cases parsed : inner p.code with
    | none => rw [parsed] at yes; cases yes
    | some remote =>
      obtain ⟨bound,called⟩ := selected parsed p.outer false
      refine ⟨remote,parsed,fullBody parsed,bound,called,?_⟩
      rw [← same]
      exact observe _ _
  · rintro ⟨_,parsed,_,_,_,observed⟩
    exact ⟨by rw [parsed]; rfl,observed.eq⟩

def Pass (strict : Bool) (src : String) :=
  strict = false ∧ ∃ ts p, LexedWith lex false src ts ∧ parse ts = some p ∧ Effects p

theorem pass_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) : Pass false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,(check_iff p).mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨rfl,ts,p,tokens,parsed,steps⟩ := ok
  exact ⟨rfl,ts,p,tokens,parsed,(check_iff p).mpr steps⟩

end JsProof.Test262.EvalForeign
