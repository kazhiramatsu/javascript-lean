import Test262TemporalRelativeRoundProgram

/-!
Allocate both reference dates after the original duration and before
the nested arrays. The traversal proof handles every row of the table
in the same pristine realm, preserving all prior allocations.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelativeRound
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Live Site)
open TemporalRound (Point Held Created Args)
open TemporalDelta (Row)
open TemporalTypes (negateDuration)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved resolved)
open Objects.Temporal.Options (Measure Field Step)
open Objects.Temporal.Rounding (Mode)
open GeneratorMeta (V ascii key guarded unpack)
variable {S : Type} {w t v z : World S} {r : Realm} {i j id l fn g : ObjectId}
  {d e : Duration} {a b : Date} {m : Mode} {unit : Text} {xs : List Literal} {strict : Bool}
open TemporalPrecision (Pristine Bag)
open TemporalInvalid.Example (box)
open TemporalDelta (triple write seen)

variable {p : Program}

def Constructors (strict : Bool) (r : Realm) (w : World S) :=
  Resolved strict w.heap r.root r.ctor (.ctor "Duration") ∧ r.calls r.ctor = true ∧
    ∃ k, Resolved strict w.heap r.root k (.ctor "PlainDate") ∧ r.calls k = true

theorem constructors (strict : Bool) (h : Home r fn g w) : Constructors strict r w := by
  obtain ⟨k,slot,_,enabled⟩ := h.ctor
  exact ⟨resolved strict (.ctor h.live.first),h.callable.1,k,resolved strict (.ctor slot),enabled⟩

def Executed (strict : Bool) (r : Realm) (fn g : ObjectId) (p : Program)
    (d : Duration) (a b : Date) (m : Mode) (w z : World S) :=
  ∃ i j l t v u, Constructors strict r w ∧ Created r w (duration d) i t ∧
    Constructors strict r t ∧ Created r t (date a) j v ∧
    Constructors strict r v ∧ Created r v (date b) l u ∧
    TemporalRound.Table r (write r) seen (StepPair strict m r fn g d a b i j l) p.rows u z ∧
    w.extendsHeap z

def Verified (strict : Bool) (p : Program) :=
  ∃ d a b m, Checked p d a b m ∧ ∀ (S : Type) (r : Realm) fn g (w : World S),
    Home r fn g w → ∃ z, Executed strict r fn g p d a b m w z

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  obtain ⟨d,a,b,m,h⟩ := checked ok
  refine ⟨_,_,_,_,h,?_⟩
  intro S r fn g w ctx
  obtain ⟨i,t,first,held,wt⟩ := TemporalRound.create r w (p := duration d) h.base.valid
  obtain ⟨j,v,left,fwd,tv⟩ := TemporalRound.create r t (p := date a) h.left.valid
  obtain ⟨l,u,right,bwd,vu⟩ := TemporalRound.create r v (p := date b) h.right.valid
  have wv := World.append wt tv
  have wu := World.append wv vu
  have recv : Receivers r u d a b i j l :=
    ⟨held.more (World.append tv vu),fwd.more vu,bwd⟩
  have along : TemporalInfinity.Along (StepPair strict m r fn g d a b i j l) p.rows u := by
    intro x mem next un
    exact pair strict (ctx.keep (World.append wu un)) (recv.keep un) h.neg
      ((Values.checked_all _ _).mp h.tests x mem)
  obtain ⟨z,run,uz⟩ := TemporalRound.table r (entries r h.tests) along h.small
  exact ⟨_,i,j,l,t,v,u,constructors strict ctx,first,constructors strict (ctx.keep wt),left,
    constructors strict (ctx.keep wv),right,run,World.append wu uz⟩

end JsProof.Test262.TemporalRelativeRound
