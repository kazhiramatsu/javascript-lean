import Test262SineClosureParse

/-!
A complete Script proof can be instantiated with any approximation of the sine function. No numerical derivative tolerance is needed for either scope assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SineClosure
open Objects (Object ObjectId Heap Descriptor Get)
open GeneratorMeta (V key str num fn hidden ascii unpack repack)
open FunctionReturn (Frame Env enter fetch)
open FunctionNew (base ordinary ordinaryFunction deny)
open Compound.BinaryArithmetic (sum quotient)
open Values (Number Text)

def Pass (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed strict p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff strict).mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,ok⟩ := ok
  exact ⟨ts,p,tokens,parsed,(check_iff strict).mpr ok⟩

theorem Pass.result {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ Read.script ts = some (p,[]) ∧
      ∀ impl, ∃ out, run impl strict = some out ∧ out.observed = p ∧
        Computes impl half out.sample ∧
        out.after.own (key "__val") = some (.data (wrap out.sample.result) true true false) ∧
        out.after.own (key "sinx") = none ∧
        out.after.own (key "derivative") = none := by
  obtain ⟨ts,p,tokens,parsed,ok⟩ := ok
  refine ⟨ts,p,tokens,parse_iff.mp parsed,?_⟩
  intro impl
  obtain ⟨out,ran,agree⟩ := ok impl
  obtain ⟨computed,_,value,priv,factoryName,_⟩ := scope ran
  exact ⟨out,ran,agree,computed,value,priv,factoryName⟩

end JsProof.Test262.SineClosure
