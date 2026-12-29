import Test262TemporalDurationInfinityLoops

/-!
First run the primitive sweep, then allocate the shared object and
execute every valueOf sweep against it. The original receiver, both
arrays and the method identity survive every new argument, overflow
bag and error allocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationInfinity
open Objects Objects.Temporal
open Values (Text Number)
open TemporalInvalid (Realm Site Fixture Live)
open GeneratorMeta (ascii key V)
open TemporalTypes (Part durationKeys Clean)
open TemporalInfinity (Sign Supply Holds Fetch entry overflow)

open NumberCounter (allocate load)
open TemporalFraction (Context)
variable {S : Type} {w t u : World S} {r : Realm} {s : Site} {p : Program}
  {i j : ObjectId} {k : Part} {v : V} {sign : Sign} {strict : Bool}
  {sym : SymbolId} {probe : Option NumberCounter.Method} {opt : Option Text}

structure Initial (r : Realm) (sym : SymbolId) (p : Program) (w : World S) : Prop where
  live : Live r p.site w
  clean : Clean r w
  base : NumberHook.Base w r.objectProto sym

def Executed (strict : Bool) (r : Realm) (sym : SymbolId) (p : Program) (w t : World S) :=
  ∃ a b z v i u d,
    ArraysCreated r p w a b z ∧ PreparedOrigin r z p.origin v ∧ TemporalInvalid.Setup r v p.binding i u ∧
    Context r p.subject i u ∧ Sweep strict r sym p i b none a u d ∧
    let q := allocate d r.objectProto sym p.sign.number
    Sweep strict r sym p i b (some q) a (load d q) t ∧
    NumberCounter.Ready q t ∧ ArraysReady p a b t ∧
    Context r p.subject i t ∧ w.extendsHeap t

def Verified (strict : Bool) (p : Program) :=
  Checked p ∧ ∀ (S : Type) (r : Realm) (sym : SymbolId) (w : World S),
    Initial r sym p w → ∃ t, Executed strict r sym p w t

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  have h := checked ok
  refine ⟨h,?_⟩
  intro S r sym w init
  obtain ⟨a,b,z,created,arr,wz⟩ := arrays r w h
  obtain ⟨v,origin,zv⟩ := prepare (init.clean.preserved wz) h.2.2
  have wv := World.append wz zv
  obtain ⟨i,u,setup,ctx,vu⟩ := TemporalFraction.setup (init.live.preserved wv)
    (init.clean.preserved wv) h.1
  have zu := World.append zv vu
  have bare : Prepared p.sign sym u none := trivial
  obtain ⟨d,first,ud⟩ := sweep strict h (arr.later zu) ctx bare
  let q := allocate d r.objectProto sym p.sign.number
  have zd := World.append zu ud
  have wd := World.append wz zd
  obtain ⟨ready,de⟩ := NumberCounter.installed (init.base.preserved wd) p.sign.number
  have obj : Prepared p.sign sym (load d q) (some q) := ⟨ready,rfl,rfl⟩
  obtain ⟨t,last,et⟩ := sweep strict h (arr.later (World.append zd de))
    (ctx.preserved (World.append ud de)) obj
  have dt := World.append de et
  exact ⟨_,_,_,_,_,_,_,_,created,origin,setup,ctx,first,last,ready.preserved et,
    arr.later (World.append zd dt),ctx.preserved (World.append ud dt),World.append wd dt⟩

open TemporalInvalid.Example in
theorem realized (h : Verified strict p) :
    ∃ r sym, ∃ w t : World Unit, Initial r sym p w ∧ Executed strict r sym p w t := by
  have init : Initial realm 0 p (world p.site) :=
    ⟨live _,⟨{},rfl,rfl,fun _ => rfl⟩,⟨{},rfl,rfl,rfl⟩⟩
  obtain ⟨t,run⟩ := h.2 Unit _ _ _ init
  exact ⟨_,_,_,t,init,run⟩

end JsProof.Test262.TemporalDurationInfinity
