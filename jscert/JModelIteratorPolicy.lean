import JModelSeries

/-!
Carry the same lexical split and the same parsed program from the stricter checker through the executable plan and the reference client.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorPolicy
open Test262
variable {T P : Type}

structure Link (P : Type) where
  original : P → Prop
  check : P → Bool
  plans : Bool → P → Prop
  relation : ∀ p, original p ↔ plans false p
  checker : ∀ p, plans true p ↔ check p = true
  project : ∀ p, plans true p → plans false p

variable {lexer : String → JsProof.Result T} {parser : T → Option P}
  {src header body : String} {strict : Bool}
  {p : P} {ts : T}

def Exact (l : Link P) (lexer : String → JsProof.Result T) (parser : T → Option P)
    (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lexer strict src ts ∧ parser ts = some p ∧ l.plans true p

theorem verified (l : Link P) (ok : Exact l lexer parser strict src) :
    ∃ ts p, LexedWith lexer strict src ts ∧ parser ts = some p ∧ l.original p := by
  obtain ⟨tokens,q,lex,parse,run⟩ := ok
  exact ⟨tokens,q,lex,parse,(l.relation q).mpr (l.project q run)⟩

theorem equivalent (l : Link P) :
    Exact l lexer parser strict src ↔
      ∃ ts p, LexedWith lexer strict src ts ∧ parser ts = some p ∧ l.check p = true :=
  exists_congr fun _ => exists_congr fun p => and_congr Iff.rfl (and_congr Iff.rfl (l.checker p))

theorem replay (l : Link P) (joined : src = header ++ body)
    (comment : headerOK header = true) (lex : lexer body = .ok ts)
    (parsed : parser ts = some p) (ok : l.check p = true) (strict : Bool) :
    Exact l lexer parser strict (script strict src) :=
  ⟨ts,p,lexedWith lexer joined comment lex strict,parsed,(l.checker p).mpr ok⟩

end JsProof.JSCert.Registered.IteratorPolicy
