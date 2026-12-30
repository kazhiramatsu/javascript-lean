import Test262TemporalRelativeRejectParse

/-!
Resolve the complete Script against two independently initialized
objects or an alias of the first. Both strictness modes have a concrete
realization and a universal result on the same class of heaps.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelativeReject
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.RelativeReject (Form fails Denied dispatch)
open TemporalInvalid (Realm Site Live Row Caught)
open TemporalRound (Point Held Created)
open TemporalPrecision (Pristine Bag)
open GeneratorMeta (V key ascii guarded unpack)
variable {S : Type} {w t v z : World S} {i j k fn : ObjectId} {r : Realm}
  {p : Program} {a : Action} {x : Text} {strict : Bool}

def Second (strict : Bool) (r : Realm) (w : World S) (i : ObjectId)
    (arg : Option Input) (j : ObjectId) (t : World S) :=
  match arg with
  | none => j = i ∧ t = w
  | some y => Constructed strict r w y j t ∧ j ≠ i

def Executed (strict : Bool) (p : Program) (r : Realm) (fn : ObjectId) (w z : World S) :=
  ∃ i j t v, Constructed strict r w p.first i t ∧ Second strict r t i p.second j v ∧
    p.source.Runs strict r fn p.action i j v z ∧ w.extendsHeap z

def Verified (strict : Bool) (p : Program) :=
  ∀ (S : Type) (r : Realm) (fn : ObjectId) (w : World S), Home r fn p.action w →
    ∃ z, Executed strict p r fn w z

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  intro S r fn w home
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨one,two⟩,action⟩,rows⟩ := ok
  obtain ⟨i,t,init,obj,wt⟩ := create strict home one
  cases e : p.second with
  | none =>
    obtain ⟨z,run,tz⟩ := execute strict (home.keep wt) ⟨obj,obj⟩ action rows
    exact ⟨z,i,i,t,t,init,by rw [e];exact ⟨rfl,rfl⟩,run,World.append wt tz⟩
  | some y =>
    rw [e] at two
    obtain ⟨j,v,fresh,peer,tv⟩ := create strict (home.keep wt) (Bool.and_eq_true_iff.mp two).2
    have wv := World.append wt tv
    obtain ⟨z,run,vz⟩ := execute strict (home.keep wv) ⟨obj.more tv,peer⟩ action rows
    have diff : j ≠ i := by
      intro eq
      obtain ⟨_,_,_,created,_⟩ := fresh.2.2
      obtain ⟨_,_,_,_,node⟩ := obj.ready
      rw [← eq,created.2.2.1] at node
      cases node
    exact ⟨z,i,j,t,v,init,by rw [e];exact ⟨fresh,diff⟩,run,World.append wv vz⟩

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ r fn, ∃ w z : World Unit, Home r fn p.action w ∧ Executed strict p r fn w z

theorem prove {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have proof := verified ok strict
  have home := exampleHeap p.action
  obtain ⟨z,run⟩ := proof _ _ _ _ home
  exact ⟨_,_,lexedWith _ bind comment tokens strict,parsed,proof,_,_,_,_,home,run⟩

end JsProof.Test262.TemporalRelativeReject
