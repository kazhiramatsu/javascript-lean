import FlowPropertiesSeries

/-! The selected grammar has one complete call to verifyProperty.
    For every conforming heap and callable identity the machine must
    finish in the exact heap with that entry removed. A concrete holder
    supplies a witness independent of the universal quantification. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false

namespace JsProof.Test262.PropertyComposition
open JsProof.Objects Properties
open Flow.ObjectEffect (lift normal inspect require normal_iff inspect_iff require_iff)
open Flow (Runs)

variable {s : Statement} {p : Site} {table : Table} {ss : List Statement}

def Universal (table : Table) (s : Statement) : Prop :=
  ∃ p, Properties.lookup table s = some p ∧
    ∀ (S : Type) (call : Calls S) (h : Heap S) (i fn : ObjectId) (o : Object),
      h.node i = some o → o.own s.key = some (p.descriptor fn) →
        Evaluates call table h [⟨s,i,fn⟩] (h.setNode i (o.erase s.key))

theorem realized (ok : Universal table s) (site : Properties.lookup table s = some p)
    (call : Calls Unit) :
    let h := representative s p
    let obj : Object := { properties := [(s.key,p.descriptor 1)] }
    Evaluates call table h [⟨s,0,1⟩] (h.setNode 0 (obj.erase s.key)) := by
  obtain ⟨_,hit,run⟩ := ok
  cases Option.some.inj (site.symm.trans hit)
  exact run Unit call _ 0 1 _ rfl (Object.own_put ({} : Object) s.key (p.descriptor 1))

theorem normal_iff : Universal table s ↔ s.normal table := by
  constructor
  · intro ok
    obtain ⟨p,hit,all⟩ := ok
    obtain ⟨picked,found,decoded,bound,attrs,_⟩ :=
      single_iff.mp (realized ⟨p,hit,all⟩ hit (fun _ _ _ heap => (.typeError,heap)))
    cases Option.some.inj (hit.symm.trans found)
    obtain ⟨mem,slot⟩ := lookup_site hit
    refine ⟨p,hit,mem,slot,decoded,bound,attrs,?_⟩
    intro S call h i fn o node own
    obtain ⟨_,seen,_,_,_,steps⟩ := single_iff.mp (all S call h i fn o node own)
    cases Option.some.inj (hit.symm.trans seen)
    exact ⟨_,steps⟩
  · rintro ⟨p,site,_,_,decoded,bound,attrs,exec⟩
    refine ⟨p,site,?_⟩
    intro S call h i fn o node own
    obtain ⟨after,run⟩ := exec S call h i fn o node own
    obtain ⟨_,found,_,rfl⟩ := final_heap run
    cases Option.some.inj (node.symm.trans found)
    exact single_iff.mpr ⟨p,site,decoded,bound,attrs,run⟩

def Success (table : Table) (ss : List Statement) :=
  ∃ s, ss = [s] ∧ Universal table s

theorem success_iff : Success table ss ↔ Completes table ss := by
  constructor
  · rintro ⟨_,rfl,run⟩
    exact .single (normal_iff.mp run)
  · intro run
    cases run with
    | single ok => exact ⟨_,rfl,normal_iff.mpr ok⟩

theorem check_iff : Properties.check table ss = true ↔ Success table ss :=
  (Properties.completes_iff _ _).trans success_iff.symm

def Pass (table : Table) (strict : Bool) (effective : String) : Prop :=
  ∃ ts ss, Lexed strict effective ts ∧ Properties.parse ts = some ss ∧
    ss ≠ [] ∧ Success table ss

theorem pass_iff {strict : Bool} {effective : String} :
    Pass table strict effective ↔ Properties.Pass table strict effective := by
  constructor
  · rintro ⟨_,_,lex,parse,ne,ok⟩
    exact ⟨_,_,lex,parse,ne,success_iff.mp ok⟩
  · rintro ⟨_,_,lex,parse,ne,ok⟩
    exact ⟨_,_,lex,parse,ne,success_iff.mpr ok⟩

theorem pass (table : Table) {src header body : String} {ts : Values.Source.Tokens}
    {ss : List Statement}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : Values.Source.lexAll body = .ok ts) (parsed : Properties.parse ts = some ss)
    (nonempty : ss ≠ []) (ok : Properties.check table ss = true) (strict : Bool) :
    Pass table strict (script strict src) :=
  ⟨ts,ss,lexed bind comment tokens strict,parsed,nonempty,check_iff.mp ok⟩

end JsProof.Test262.PropertyComposition

#print axioms JsProof.Test262.PropertyComposition.realized
#print axioms JsProof.Test262.PropertyComposition.normal_iff
#print axioms JsProof.Test262.PropertyComposition.success_iff
#print axioms JsProof.Test262.PropertyComposition.check_iff
#print axioms JsProof.Test262.PropertyComposition.pass_iff
#print axioms JsProof.Test262.PropertyComposition.pass
