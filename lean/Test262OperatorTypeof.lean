import Test262OperatorTypeofRead

/-!
Checking an ordinary Script and checking one with an empty Function constructor are disjoint judgments. The latter assumes HostEnsureCanCompileStrings succeeds for those fixed empty argument lists. No caller binding or argument changes between the two Script modes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OperatorTypeof
open Values (Text Number)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor Key)
open IntrinsicType (typeOf)
open AnnexProperty (allowed permit)

def Pass (allow strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Verified allow p

theorem pass_both {allow : Bool} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (result : check allow p = true) (strict) : Pass allow strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp result⟩

theorem replay {allow strict src} :
    Pass allow strict src ↔
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check allow p = true := by
  constructor
  · rintro ⟨ts,p,seen,parsed,ok⟩
    exact ⟨ts,p,seen,parsed,check_iff.mpr ok⟩
  · rintro ⟨ts,p,seen,parsed,ok⟩
    exact ⟨ts,p,seen,parsed,check_iff.mp ok⟩

theorem gated {p allow} (ok : Verified allow p) : p.dynamic = allow := ok.1

theorem exclusive {p} (allowed : Verified true p) : ¬ Verified false p := by
  intro denied
  cases (gated allowed).symm.trans (gated denied)

theorem ordinary {strict src} (ok : Pass false strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧
    p.dynamic = false ∧ Verified false p := by
  obtain ⟨ts,p,seen,parsed,proof⟩ := ok
  exact ⟨ts,p,seen,parsed,gated proof,proof⟩

end JsProof.Test262.OperatorTypeof
