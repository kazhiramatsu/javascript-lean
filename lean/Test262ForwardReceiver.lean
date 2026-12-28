import Test262ForwardReceiverRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.ForwardReceiver

open Objects
open DescriptorScripts (Store V)

theorem reference_returned {strict : Bool} {b : Target} {i : ObjectId} {h t : Store} {v : V}
    (self : b.returnsThis = true) (done : Returned strict b h (.object i) v t) :
    v = .object i := by
  obtain ⟨j,s,step,_,rfl⟩ := done
  have eq := ArrayCallback.BindsThis.unique step
    (ArrayCallback.bindThis_iff.mp ArrayCallback.object_this)
  rw [self]
  exact (congrArg Prod.fst eq)

theorem global_returned {strict : Bool} {b : Target} {h t : Store} {x v : V}
    (sloppy : b.strict strict = false) (self : b.returnsThis = true)
    (empty : x = .undef ∨ x = .primitive .null)
    (done : Returned strict b h x v t) : v = .object global := by
  obtain ⟨j,s,step,_,rfl⟩ := done
  rw [self]
  rw [sloppy] at step
  have expected : ArrayCallback.BindsThis box global h false x (.object global) h := by
    rcases empty with rfl | rfl
    · exact .undef
    · exact .null
  exact congrArg Prod.fst (step.unique expected)

theorem primitive_returned {strict : Bool} {b : Target} {h t : Store} {x v : V}
    (sloppy : b.strict strict = false) (self : b.returnsThis = true)
    (eligible : ArrayCallback.boxable x = true)
    (done : Returned strict b h x v t) :
    ∃ i, v = .object i ∧ h.node i = none := by
  obtain ⟨j,s,step,_,rfl⟩ := done
  rw [sloppy] at step
  obtain ⟨i,_,eq,_,fresh,_⟩ := ArrayCallback.wrapper_fresh eligible step
  rw [self]
  exact ⟨i,eq,fresh⟩

def Pass (dynamic strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    BoundInvocation.distinct (names p) = true ∧ reserved p = false ∧ inScope p = true ∧
    p.dynamic = dynamic ∧ p.checks.isEmpty = false ∧ ∃ t, Ran strict p t

theorem pass {src header body : String} {ts : Runtime.Tokens} {p : Program}
    {dynamic both : Bool}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (accepted : check dynamic both p = true)
    (strict : Bool) (allowed : both = true ∨ strict = false) : Pass dynamic strict (script strict src) := by
  obtain ⟨_,distinct,keys,active⟩ := scoped_script parsed
  exact ⟨ts,p,lexedWith lexAll joined comment lex strict,parsed,distinct,keys,active,
    justified accepted strict allowed⟩

end JsProof.Test262.ForwardReceiver
