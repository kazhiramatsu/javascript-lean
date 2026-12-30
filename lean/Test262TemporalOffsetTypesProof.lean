import Test262TemporalOffsetTypesRun

/-!
Compose the declarations and loops without resetting object identity
between options or reconstructing a fresh record between comparisons.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOffsetTypes
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRelativeReject (Method Action)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo Global Caught Fault Part)
open TemporalCalendar (Sample Make)
open TemporalRound (Held Created Point)
open GeneratorMeta (V key ascii)
open TemporalZoneTypes (Plain Encoded encoded)
variable {S : Type} {w t u z : World S} {r : Realm} {te : TypeErrorInfo}
  {b : Entry} {p : Program} {strict : Bool} {v : V} {x : Text} {opt : Option Text}
  {i j k : ObjectId} {m : Method} {a : TemporalZoneBag.Kind} {fn : ObjectId}

def Executed (strict : Bool) (p : Program) (r : Realm) (te : TypeErrorInfo)
    (fn : ObjectId) (w z : World S) :=
  ∃ i j a k vs t u y h, Initial strict r p.entry w i j t ∧ Declare r p t a u ∧
    Evaluated r u p.offsets vs y ∧ TemporalTypes.Literal r y vs k h ∧
    Outer strict r te fn p i j a k vs h z ∧ w.extendsHeap z

def Verified (strict : Bool) (p : Program) :=
  ∀ (S : Type) (r : Realm) (te : TypeErrorInfo) (fn : ObjectId) (w : World S),
    Home r te fn p.entry w → ∃ z, Executed strict p r te fn w z

theorem verified (ok : approved p = true) (strict : Bool) : Verified strict p := by
  intro S r te fn w h
  rw [approved,check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨modes,small⟩,good⟩,labels⟩ := ok
  obtain ⟨i,j,t,init,pair,wt⟩ := initial strict h
  obtain ⟨a,u,decl,tu,items⟩ := declaration (p := p) r t modes
  obtain ⟨vs,y,ev,size,safe,uy⟩ := evaluate r u good labels
  have bound : vs.length ≤ Arrays.maxLength := by rw [size]; exact small.2
  obtain ⟨k,f,arr,reads,yf⟩ := TemporalTypes.literal r y bound
  have uf := World.append uy yf
  have tf := World.append tu uf
  have wf := World.append wt tf
  obtain ⟨z,done,fz⟩ := outer (p := p) (a := a) strict (h.keep wf) (pair.more tf)
    (fun v mem _ e => safe v mem _ (World.append yf e)) reads modes (fun eq => (items eq).later uf)
  exact ⟨z,_,_,_,_,_,_,_,_,_,init,decl,ev,arr,done,World.append wf fz⟩

end JsProof.Test262.TemporalOffsetTypes
