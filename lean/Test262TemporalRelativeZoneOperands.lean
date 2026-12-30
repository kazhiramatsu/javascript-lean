import Test262TemporalRelativeZoneOptions

/-!
A method on instance reuses the constructor result across callbacks.
The static call constructs two fresh duration arguments each time.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelativeZone
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRelativeReject (Method Action Home Operands Entered ReadMethod)
open TemporalInvalid (Realm Live Caught text)
open TemporalRound (Point Held Created)
open GeneratorMeta (V key ascii guarded unpack)
open TemporalZoneBag (Civil Convert)
open ZoneString (Zone Verdict)
open ISO.Bounds (zoneNS)
variable {S : Type} {w t v z : World S} {i j k fn : ObjectId} {r : Realm}
  {p : Program} {m : Method} {x : Text} {strict bad : Bool} {q : Zone}

open TemporalRelativeReject (Constructed DurationAt)

def Init (strict : Bool) (r : Realm) (w : World S) (x : Input)
    (d : Duration) (i : ObjectId) (t : World S) :=
  Constructed strict r w x i t ∧ Created r w (duration d) i t ∧ Held r t (duration d) i

theorem construct {a : Input} {d : Duration} (strict : Bool) (home : Home r fn (action m) w)
    (fam : a.family = .duration) (eq : TemporalRound.prepare a = some (duration d)) :
    ∃ i t, Init strict r w a d i t ∧ w.extendsHeap t := by
  have ready : TemporalRelativeReject.prepared a = true := by
    rw [TemporalRelativeReject.prepared,fam,eq]; rfl
  obtain ⟨i,t,ctor,_,ext⟩ := TemporalRelativeReject.create strict home ready
  obtain ⟨pt,in_,_,made,held⟩ := ctor.2.2
  have same : pt = duration d :=
    Option.some.inj (in_.conversion.symm.trans (TemporalRound.converted eq).conversion)
  subst pt
  exact ⟨_,_,⟨ctor,made,held⟩,ext⟩

def Ready (r : Realm) (m : Method) (receiver : ObjectId) (w : World S) : Prop :=
  if m = .compare then True else Held r w (duration one) receiver

theorem Ready.keep (h : Ready r m i w) (more : w.extendsHeap t) : Ready r m i t := by
  unfold Ready at *
  split at h <;> rename_i eq <;> simp only [eq, ↓reduceIte]
  exact h.more more

def Initial (strict : Bool) (r : Realm) (w : World S) (m : Method) (i : ObjectId) (t : World S) :=
  if m = .compare then t = w else Init strict r w first one i t

theorem initial (strict : Bool) (home : Home r fn (action m) w) :
    ∃ i t, Initial strict r w m i t ∧ Ready r m i t ∧ w.extendsHeap t := by
  by_cases e : m = .compare
  · exact ⟨0,w,by rw [Initial,ite_eq_left e],by rw [Ready,ite_eq_left e];trivial,World.unchanged _⟩
  obtain ⟨i,t,made,more⟩ := construct (a := first) (d := one) strict home rfl rfl
  exact ⟨i,t,by rw [Initial,ite_eq_right e];exact made,by rw [Ready,ite_eq_right e];exact made.2.2,more⟩

def Arguments (strict : Bool) (r : Realm) (w : World S) (m : Method)
    (receiver i j : ObjectId) (t : World S) :=
  if m = .compare then ∃ u, Init strict r w first one i u ∧ Init strict r u zero {} j t ∧
    j ≠ i ∧ Held r t (duration one) i
  else i = receiver ∧ j = i ∧ t = w ∧ Held r w (duration one) receiver

theorem arguments (strict : Bool) (home : Home r fn (action m) w) (ready : Ready r m k w) :
    ∃ i j t, Arguments strict r w m k i j t ∧ Operands r t i j ∧ w.extendsHeap t := by
  by_cases e : m = .compare
  · obtain ⟨i,u,a,wu⟩ := construct (a := first) (d := one) strict home rfl rfl
    obtain ⟨j,t,b,ut⟩ := construct (a := zero) (d := {}) strict (home.keep wu) rfl rfl
    have neq : j ≠ i := by
      intro eq
      obtain ⟨_,_,_,_,node⟩ := a.2.2.ready
      rw [← eq,b.2.1.2.2.1] at node
      cases node
    refine ⟨i,j,t,?_,⟨⟨_,a.2.2.more ut,rfl,a.2.1.2.1⟩,⟨_,b.2.2,rfl,b.2.1.2.1⟩⟩,World.append wu ut⟩
    rw [Arguments,ite_eq_left e]
    exact ⟨u,a,b,neq,a.2.2.more ut⟩
  rw [Ready,ite_eq_right e] at ready
  have obj : DurationAt r w k := ⟨_,ready,rfl,by decide⟩
  refine ⟨k,k,w,?_,⟨obj,obj⟩,World.unchanged _⟩
  rw [Arguments,ite_eq_right e]
  exact ⟨rfl,rfl,rfl,ready⟩

end JsProof.Test262.TemporalRelativeZone
