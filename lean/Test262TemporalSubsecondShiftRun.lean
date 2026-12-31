import Test262TemporalSubsecondShiftTrace

/-!
Both constructor calls produce distinct references. The first eight operations run while the local Number and second receiver are still uninitialized.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSubsecondShift
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.SubsecondShift
open TemporalInvalid (Realm Site Live)
open TemporalDurationString (Ambient Expect agree Observed Stored Make allocate make_duration)
open TemporalDurationTables (site)
open TemporalTypes (Bag Part Clean durationKeys)
open TemporalBuiltin (Resolved resolved ValueSlot PrototypeSlot)
open GeneratorMeta (V key ascii)
open IntrinsicOwn (HasSlot)
variable {S : Type} {w t u v z : World S} {i j k l : ObjectId} {f : Family}
  {sub strict : Bool} {x y : Payload} {d : Duration} {big : Nat} {a : Term} {e : Env} {q : Query} {p : Program}

structure Binding (strict : Bool) (e : Env) (f : Family) (a : Input) (w : World S)
    (x : Payload) (i : ObjectId) (t : World S) : Prop where
  resolves : Resolved strict w.heap e.base.root e.base.ctor (.ctor a.family.name)
  callable : e.base.calls e.base.ctor = true
  family : a.family = f
  valid : a.Valid x
  created : Make e.base w x i t

theorem bind (strict : Bool) (c : Context e f sub w) (ok : allowed f = true)
    (precise : Resolution.Captured big big) {src : Input} (valid : src.Valid x)
    (same : src.family = f) :
    ∃ i t, Binding strict e f src w x i t ∧ Enabled e f sub big i x t ∧ w.extendsHeap t := by
  obtain ⟨i,t,made,held,ext⟩ := allocate e.base w valid.2.2.2
  have path := c.main.live.first
  change ValueSlot _ _ f.name _ at path
  rw [← same] at path
  exact ⟨i,t,⟨resolved _ (.ctor path),c.constructor,same,valid,made⟩,
    ⟨c.keep ext,ok,precise,held,valid.2.2.1.trans same⟩,ext⟩

def Executed (strict : Bool) (e : Env) (p : Program) (w t : World S) :=
  ∃ x y i j u v z a, Checked p x y ∧ Locals strict p.family i j p.big ∧
    Binding strict e p.family p.start w x i u ∧
    Trace strict e p.family p.sub p.big i x u p.first v ∧
    Trace strict e p.family p.sub p.big i x v p.middle z ∧
    Binding strict e p.family p.next z y j a ∧ i ≠ j ∧
    Trace strict e p.family p.sub p.big j y a p.last t

def Verified (strict : Bool) (p : Program) :=
  ∀ {S} (e : Env) (w : World S), Context e p.family p.sub w →
    ∃ t, Executed strict e p w t ∧ w.extendsHeap t

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  obtain ⟨x,y,h⟩ := checked ok
  intro S e w ctx
  obtain ⟨i,u,start,g,wu⟩ := bind strict ctx h.kind h.precise h.first rfl
  obtain ⟨v,one,uv⟩ := trace strict g h.one
  obtain ⟨z,two,vz⟩ := trace strict (g.more uv) h.two
  have live := g.more (World.append uv vz)
  obtain ⟨j,a,next,k,za⟩ := bind strict live.context h.kind h.precise h.last h.same
  have distinct : i ≠ j := by
    intro eq
    have blank := next.created.created.2.1
    rw [← eq,live.receiver.node] at blank
    cases blank
  obtain ⟨t,three,atEnd⟩ := trace strict k h.three
  exact ⟨t,⟨x,y,i,j,u,v,z,a,h,locals _ _ _ _ _,start,one,two,next,distinct,three⟩,
    World.append wu (World.append uv (World.append vz (World.append za atEnd)))⟩

theorem realized (ok : check p = true) (strict : Bool) :
    ∃ e, ∃ w t : World Unit, Context e p.family p.sub w ∧ Executed strict e p w t := by
  obtain ⟨_,_,proof⟩ := checked ok
  have start := Example.context proof.kind p.sub
  obtain ⟨_,run,_⟩ := verified ok strict _ _ start
  exact ⟨_,_,_,start,run⟩

end JsProof.Test262.TemporalSubsecondShift
