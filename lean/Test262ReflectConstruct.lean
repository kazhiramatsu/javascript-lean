import Test262ReflectConstructRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.ReflectConstruct
open DescriptorScripts (Modes)
open ReflectAbrupt (intact lexAll)

def check (_ : Modes) (helper : Bool) : List Code → Bool
  | .functionDecl name :: p => (!helper && p.any observation) && (run (declare name) p).isSome
  | _ => false

def Verified (helper : Bool) : List Code → Prop
  | .functionDecl name :: p => (!helper && p.any observation) = true ∧
      ∃ h, Steps (declare name) p h
  | _ => False

theorem verified {m : Modes} {helper : Bool} {p : List Code}
    (ok : check m helper p = true) : Verified helper p := by
  match p with
  | .functionDecl name :: commands =>
    simp only [check,Bool.and_eq_true] at ok
    refine ⟨?_,?_⟩
    · rw [Bool.and_eq_true]
      exact ok.1
    · cases hit : run (declare name) commands with
      | none => rw [hit] at ok; cases ok.2
      | some h => exact ⟨h,run_iff.mp hit⟩
  | [] => cases ok
  | .ordinary _ :: _ | .getter _ :: _ | .check .. :: _ => cases ok

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧
    intact ts = true ∧ reader (ts.map Lex.Token.kind) = some p ∧ Verified helper p

theorem pass {src header body : String} {ts : Lex.Tokens} {p : List Code}
    {m : Modes} {helper : Bool} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : lexAll body = .ok ts) (syntaxOk : parse ts = some p)
    (evaluated : check m helper p = true) (strict : Bool) (_ : m.includes strict = true) :
    Pass helper strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokenized strict,(parsed syntaxOk).1,(parsed syntaxOk).2,
    verified evaluated⟩

end JsProof.Test262.ReflectConstruct
