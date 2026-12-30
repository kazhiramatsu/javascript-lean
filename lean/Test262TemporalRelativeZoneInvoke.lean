import Test262TemporalTableMonths
import Test262TemporalRelativeZoneOperands

/-!
Resolve the callee, evaluate arguments in order, enter the selected
method and bind the completion to this callback's assertion.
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

structure Call (strict : Bool) (r : Realm) (fn : ObjectId) (m : Method) (receiver : ObjectId)
    (bad : Bool) (x : Text) (w z : World S) : Prop where
  listed : m.site.target.Listed
  resolution : TemporalBuiltin.Resolved strict w.heap r.root r.fn m.site.target
  callable : r.calls r.fn = true
  lookup : ReadMethod r m receiver w
  evaluation : ∃ i j u bag v id t y,
    Arguments strict r w m receiver i j u ∧
    TemporalTypes.Made r u (start.bag x) bag v ∧
    id = v.heap.nodes.length ∧ t = v.push ((options m bag).object r fn) none ∧
    Entered r m i j id t y ∧
    Before y m id bag ∧ Outcome r y m id bag x bad z

theorem call (strict : Bool) (home : Home r fn (action m) w) (ready : Ready r m k w)
    (ok : accepted bad x = true) :
    ∃ z, Call strict r fn m k bad x w z ∧ w.extendsHeap z := by
  have member : ReadMethod r m k w := by
    intro proto
    cases m with
    | compare => cases proto
    | round | total =>
      rw [Ready,ite_eq_right (by decide)] at ready
      exact TemporalInvalid.Ready.method ready.ready home.live proto
  obtain ⟨i,j,u,args,pair,wu⟩ := arguments strict home ready
  obtain ⟨bag,v,made,nested,uv⟩ := TemporalTypes.made r u (start.bag x)
  obtain ⟨_,node,_,vt⟩ := World.push_state v ((options m bag).object r fn) none
  have ut := World.append uv vt
  obtain ⟨y,entry,ty⟩ := TemporalRelativeReject.entered m v.heap.nodes.length (pair.more ut)
  have wy := World.append wu (World.append ut ty)
  obtain ⟨before,z,proof,yz⟩ := outcome (home.keep wy) (ty.2 _ _ node).1
    (nested.preserved (World.append vt ty)) ok
  exact ⟨z,⟨TemporalBuiltin.listed (Bool.and_eq_true_iff.mp (admitted m)).1,
    home.live.resolved strict,home.live.callable,member,i,j,u,bag,v,_,_,y,args,made,rfl,rfl,
    entry,before,proof⟩,World.append wy yz⟩

def RunBlock (strict : Bool) (r : Realm) (fn : ObjectId) (m : Method)
    (receiver : ObjectId) (b : Block) (w z : World S) :=
  TemporalInfinity.Loop r b.array text (Call strict r fn m receiver b.raises) b.xs w z

theorem runBlock {b : Block} (strict : Bool) (home : Home r fn (action m) w)
    (ready : Ready r m k w) (ok : b.checked = true) :
    ∃ z, RunBlock strict r fn m k b w z ∧ w.extendsHeap z := by
  rw [Block.checked,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  apply TemporalInfinity.loop r b.array text _ ok.1.2
  intro x mem z more
  exact call strict (home.keep more) (ready.keep more) (TemporalTable.eachOfAll ok.2 _ mem)

end JsProof.Test262.TemporalRelativeZone
