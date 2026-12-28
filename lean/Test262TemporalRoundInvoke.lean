import Test262TemporalRoundBindings

/-!
A round call allocates an options object, checks its receiver,
reads each field in order and allocates a result. The final assertion
examines the internal slots of precisely the returned object.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
namespace JsProof.Test262.TemporalRound
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live)
open TemporalOptions (Clean Visible fieldKey)
open TemporalConstruct (Input Literal)
open Rounding (Mode)
open GeneratorMeta (V key ascii unpack guarded)
open Values (Text)

variable {S : Type} {w v z : World S} {r : Realm} {i j : ObjectId} {f : Family}
  {m : Mode} {u : Objects.Temporal.Options.Measure} {strict : Bool}
variable {p : Point} {a : Args} {b : Row} {view : View} {k : Options.Kind}

structure Settings (r : Realm) (w : World S) (a : Args) (k : Options.Kind) (f : Family)
    (j : ObjectId) (v : World S) : Prop where
  fresh : w.heap.node j = none
  object : j = w.heap.nodes.length ∧ v = w.push (a.bag r) none
  noBrand : v.internal j = none
  order : ∃ steps, Options.readOrder k f = some steps ∧
    Reads v j a k steps (Options.untilError k a.lookup steps)

theorem settings (clean : Clean r w) (ok : a.accepts k f = true) :
    ∃ j v, Settings r w a k f j v ∧ w.extendsHeap v := by
  obtain ⟨fresh,node,blank,later⟩ := World.push_state w (a.bag r) none
  have seen := a.visible (clean.preserved later) node
  exact ⟨_,_,⟨fresh,⟨rfl,rfl⟩,blank,accepted seen ok⟩,later⟩

def Point.site (p : Point) : Site := ⟨p.payload.family,.round⟩

structure Call (strict : Bool) (r : Realm) (p : Point) (i : ObjectId)
    (view : View) (m : Mode) (b : Row) (w z : World S) : Prop where
  resolved : TemporalBuiltin.Resolved strict w.heap r.root r.fn p.site.target
  callable : r.calls r.fn = true
  method : TemporalInvalid.MemberLookup r p.site w i
  body : ∃ j v out o, Settings r w ⟨b.unit,ascii m.name,none⟩ .round p.payload.family j v ∧
    TemporalInvalid.Enters p.site v i [.object j] ∧ v.internal i = some p.payload ∧
    Result p m b.unit out ∧ Created r v ⟨out,p.offset⟩ o z ∧
    z.internal o = some out ∧ Observed view out b.target

theorem call (strict : Bool) (live : Live r p.site w) (clean : Clean r w)
    (receiver : Held r w p i) (ok : test p view m b = true) :
    ∃ z, Call strict r p i view m b w z ∧ w.extendsHeap z := by
  obtain ⟨out,passed,obs⟩ := tested ok
  obtain ⟨j,v,read,wv⟩ := settings clean passed.options
  obtain ⟨o,z,created,held,vz⟩ := create r v (p := ⟨out,p.offset⟩) passed.valid
  have h := receiver.more wv
  have member := Ready.method (s := p.site) receiver.ready live rfl
  have enter := TemporalInvalid.enters (s := p.site) h.ready [.object j]
  exact ⟨_,⟨live.resolved strict,live.callable,member,j,v,out,o,read,enter,h.slot,passed,
    created,held.slot,obs⟩,World.append wv vz⟩

end JsProof.Test262.TemporalRound
