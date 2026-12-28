import Test262ResourceConstructRun

set_option backward.match.sparseCases false
namespace JsProof.Test262.ResourceConstruct
open ResourceBuiltin

def verify (helper : Bool) (p : Program) := decide (helper = p.form.helper) &&
  (run p.k (realm p.k) p.form).isSome

def Verified (helper : Bool) (p : Program) :=
  helper = p.form.helper ∧ ∃ t, run p.k (realm p.k) p.form = some t ∧
    ∀ m, p.form = .method m →
      Constructors.PassedProbe ResourceMetadata.table .sameValue (methodPath p.k m)

theorem verified {helper p} : verify helper p = true ↔ Verified helper p := by
  constructor
  · intro ok
    obtain ⟨flag,done⟩ := Bool.and_eq_true_iff.mp ok
    cases result : run p.k (realm p.k) p.form with
    | none => rw [result] at done; cases done
    | some t =>
      refine ⟨of_decide_eq_true flag,t,result,?_⟩
      intro m eq
      rw [eq] at result
      exact (attempted result).1
  · rintro ⟨rfl,t,hit,_⟩
    rw [verify,hit,decide_eq_true rfl]
    rfl

def Accepted (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified helper p

theorem proved {src header body : String} {ts : Tokens} {p : Program} {helper : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify helper p = true) (strict : Bool) : Accepted helper strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified.mp ok⟩

def check := verify false
def Pass := Accepted false

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  proved bind comment tokens parsed ok strict

end JsProof.Test262.ResourceConstruct
