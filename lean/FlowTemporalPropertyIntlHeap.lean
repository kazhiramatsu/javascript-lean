import FlowTemporalPropertyIntlRead

/-!
Both requested slots must be present in one heap. The holder identities
are arbitrary and may coincide. A concrete two-holder heap rules out
vacuous proofs. Only the key at the second site is removed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlPropertyComposition
open Values Objects Properties
open TemporalPropertyComposition (Trace valid valid_branch)
open IntlProperty (table)
variable {s q : Statement} {p : IntlProperty.Program} {strict : Bool}
  {r : TemporalMetadata.Read} {first site : Site}

variable {S : Type} {call : Calls S} {h t : Heap S} {a o : Object}
  {j i f fn : ObjectId}

def Joint (s q : Statement) (r : TemporalMetadata.Read) (first site : Site) : Prop :=
  ∀ (S : Type) (call : Calls S) (h : Heap S)
    (j f i fn : ObjectId) (a o : Object),
    h.node j = some a → a.own q.key = some (first.descriptor f) →
    h.node i = some o → o.own s.key = some (site.descriptor fn) →
    Trace call (table s) h q j (some r) [⟨s,i,fn⟩] (h.setNode i (o.erase s.key))

theorem final_iff (ok : Joint s q r first site)
    (atFirst : h.node j = some a) (firstSlot : a.own q.key = some (first.descriptor f))
    (atTarget : h.node i = some o) (targetSlot : o.own s.key = some (site.descriptor fn)) :
    Trace call (table s) h q j (some r) [⟨s,i,fn⟩] t ↔
      t = h.setNode i (o.erase s.key) := by
  have exec := ok S call h j f i fn a o atFirst firstSlot atTarget targetSlot
  constructor
  · intro another
    have split := TemporalPropertyComposition.trace_iff (r := some r)
      (call := call) (table := table s) (rest := [⟨s,i,fn⟩]) (t := t) atFirst firstSlot
    exact PropertyComposition.unique (split.mp another).2
      ((TemporalPropertyComposition.trace_iff atFirst firstSlot).mp exec).2
  · intro expected; cases expected; exact exec

def holder (s : Statement) (site : Site) (fn : ObjectId) : Object :=
  { properties := [(s.key,site.descriptor fn)] }

def witness (s q : Statement) (first site : Site) : Heap Unit :=
  ⟨[holder q first 2, holder s site 3, {}, {}],()⟩

theorem holder_entry (s : Statement) (site : Site) (fn : ObjectId) :
    (holder s site fn).own s.key = some (site.descriptor fn) :=
  Object.own_put ({} : Object) s.key (site.descriptor fn)

theorem realized (ok : Joint s q r first site) (call : Calls Unit) :
    let h := witness s q first site
    Trace call (table s) h q 0 (some r) [⟨s,1,3⟩]
      (h.setNode 1 ((holder s site 3).erase s.key)) :=
  ok Unit call _ 0 2 1 3 _ _ rfl (holder_entry q first 2) rfl (holder_entry s site 3)

theorem joint_iff (hit : Properties.lookup (table s) s = some site) :
    Joint s q r first site ↔
      TemporalMetadata.Observed q first (some r) ∧
      PropertyComposition.Universal (table s) s := by
  constructor
  · intro ok
    have got := realized ok (fun _ _ _ u => (.typeError,u))
    have node : (witness s q first site).node 0 = some (holder q first 2) := rfl
    obtain ⟨seen,ran⟩ := (TemporalPropertyComposition.trace_iff node
      (holder_entry q first 2)).mp got
    obtain ⟨found,lookup,name,size,attrs,_⟩ := PropertyComposition.single_iff.mp ran
    cases Option.some.inj (hit.symm.trans lookup)
    obtain ⟨member,slot⟩ := lookup_site hit
    exact ⟨seen,PropertyComposition.normal_iff.mpr
      ⟨site,hit,member,slot,name,size,attrs,Properties.executes s site size⟩⟩
  · rintro ⟨seen,_,found,all⟩
    cases Option.some.inj (hit.symm.trans found)
    intro S call h j f i fn a o node own target entry
    exact (TemporalPropertyComposition.trace_iff node own).mpr
      ⟨seen,all S call h i fn o target entry⟩

theorem same_path (ok : Joint s s r site site) (node : h.node i = some o)
    (own : o.own s.key = some (site.descriptor fn)) :
    Trace call (table s) h s i (some r) [⟨s,i,fn⟩] t ↔
      t = h.setNode i (o.erase s.key) :=
  final_iff ok node own node own

end JsProof.Test262.IntlPropertyComposition
