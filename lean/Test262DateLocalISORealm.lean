import Test262DateISORealm
import Test262DateRelativeClock
import ObjectDateTimeClip

/-!
The offset and time methods on one prototype. Both read the same date
and leave the realm unchanged. A UTC host gives an offset of zero.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateLocalISO
open Objects Objects.Dates
open DateISORealm (realm)
open DateHintRealm (fn)
open GeneratorMeta (key)

def proto := DateJSONRealm.put DateJSONRealm.proto "getTimezoneOffset" 23
def initial : World Unit :=
  let w := DateISORealm.world () [fn]
  {w with heap := w.heap.setNode 1 proto}

def offset := {realm with fn := 23, calls := fun i => realm.calls i || i == 23}

structure Ready (w : World Unit) : Prop where
  utc : DateISORealm.Ready w
  offsetMethod : DateRealm.Live offset .offset w

theorem ready : Ready initial := by
  have regular : DateRealm.Live realm .getTime initial :=
    ⟨⟨DateISORealm.owner,rfl,rfl⟩,⟨proto,rfl,rfl⟩,⟨fn,rfl,rfl,rfl⟩,
      ⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,rfl,rfl,rfl,
      ⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,rfl⟩
  exact ⟨⟨regular,⟨regular.ctor,regular.method,regular.function,regular.inherited,
      rfl,rfl,rfl,⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,rfl⟩,
      ⟨DateISORealm.owner,rfl,rfl⟩,⟨proto,rfl,rfl⟩,rfl⟩,
    ⟨regular.ctor,⟨proto,rfl,Object.own_put _ _ _⟩,⟨fn,rfl,rfl,rfl⟩,regular.inherited,
      rfl,rfl,rfl,regular.base,regular.bare⟩⟩

theorem Ready.keep {w t} (pre : Ready w) (ext : w.extendsHeap t) : Ready t :=
  ⟨pre.utc.keep ext,pre.offsetMethod.preserved ext⟩

structure Adjusted (w : World Unit) (i : ObjectId) (n : Int) : Prop where
  time : DateRealm.Resolved realm .getTime w i
  timeRead : enter w (.object i) [] (getter .getTime) = some (.normal (.finite n),w)
  zone : DateRealm.Resolved offset .offset w i
  zoneRead : enter w (.object i) [] (getter .offset) = some (.normal (.finite 0),w)
  scaled : DateExpr.Evaluated [] DateRelative.multiply 0
  subtracted : DateExpr.Evaluated [] (DateRelative.subtract n) n
  clipped : TimeClip.Clips (.ofInt n) (.finite n)

theorem adjusted {w i n} (pre : Ready w) (obj : DateRealm.Holds realm w i (.finite n))
    (small : exact n = true) : Adjusted w i n :=
  ⟨DateRealm.resolved pre.utc.base obj,(same_heap obj.slot rfl).1,
    DateRealm.resolved pre.offsetMethod ⟨obj.node,obj.slot,obj.valid⟩,(same_heap obj.slot rfl).1,
    DateRelative.scaled,DateRelative.relative small,TimeClip.run_iff.mp (TimeClip.exact obj.valid)⟩

end JsProof.Test262.DateLocalISO
