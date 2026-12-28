import Test262TemplateValuesRead

/-!
The tokenization and argument observations bind the whole Script.
Both positive mode runs are checked against the same original text.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateValues
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open Objects.Assign (indexKey lengthKey)
open Objects.Integrity (protect protect_holds Holds)
def Pass (caller : Bool) (src : String) :=
  ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ Effects caller p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff strict).mp ok⟩

theorem replay {caller src} (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,ok⟩ := ok
  exact ⟨ts,p,tokens,parsed,(check_iff caller).mpr ok⟩




theorem Pass.source {caller src} (ok : Pass caller src) :
    ∃ header body ts p, src = script caller (header ++ body) ∧ headerOK header = true ∧
      Scanner.Scanned [] false (bytes body) ts ∧
      Read.script ts = some (p,[]) ∧ Effects caller p := by
  obtain ⟨ts,p,⟨header,body,text,clean,tokens⟩,parsed,observed⟩ := ok
  exact ⟨_,_,_,_,text,clean,scanned tokens,parse_iff.mp parsed,observed⟩

end JsProof.Test262.TemplateValues
