import Test262TemporalLargeShiftStage
import ObjectTemporalConstrainOptions

/-!
The record conversion must succeed. It performs the ordered property
reads and allocates a fresh duration, followed by another one for
subtraction. Constrain is the default with no second argument. Catch a
fresh RangeError only after an out-of-range calendar result.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLargeShift
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalLex (take Reader word string arrow)
open TemporalInvalid (Realm Live Site Ready Caught)
open TemporalTypes (Bag Stored Available Clean duration validDuration negateDuration)
open TemporalStringPrecision (Bound bound Saved)
open GeneratorMeta (key ascii V)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
variable {S : Type} {r : Realm} {i j k m n off a : ObjectId} {w t z h u : World S}
variable {strict sub : Bool} {row : Row} {ns rows : List Row} {p : Program}
variable {vs : List V} {val : V} {v : Payload}
open TemporalShiftError (site)
open Constrain (Form observe overflow)

def Row.amount (row : Row) (sub : Bool) :=
  if sub then negateDuration (duration row.fields) else duration row.fields

def Row.ok (v : Payload) (sub : Bool) (row : Row) :=
  validDuration row.fields sub && LargeShift.check v (row.amount sub)

def Implicit :=
  Options.parameter .optional Form.omitted.value = .normal Form.omitted.resolve ∧
    ∀ call, (observe .omitted call [.overflow]).bind (fun xs => xs.head?.bind overflow) =
      some (Options.ascii "constrain")

structure Context (r : Realm) (sub : Bool) (v : Payload) (i : ObjectId) (w : World S) : Prop where
  live : Live r (site v.family sub) w
  clean : Clean r w
  saved : Saved r w v i

theorem Context.keep (ctx : Context r sub v i w) (ext : w.extendsHeap t) :
    Context r sub v i t :=
  ⟨ctx.live.preserved ext,ctx.clean.preserved ext,ctx.saved.keep ext⟩

structure Invocation (r : Realm) (sub : Bool) (v : Payload) (i j : ObjectId)
    (row : Row) (w u t : World S) : Prop where
  member : TemporalInvalid.MemberLookup r (site v.family sub) w i
  callable : r.calls r.fn = true
  enter : TemporalInvalid.Enters (site v.family sub) w i [.object j]
  receiver : w.internal i = some v
  record : Stored r row.fields j w
  convert : TemporalTypes.ToDuration r w row.fields j sub u
  policy : Implicit
  failure : LargeShift.Failed v (row.amount sub)
  exception : Caught r u t
  preserved : Saved r t v i ∧ Stored r row.fields j t
  extension : w.extendsHeap t

theorem invoke (ctx : Context r sub v i w) (record : Stored r row.fields j w)
    (ok : Row.ok v sub row = true) : ∃ u t, Invocation r sub v i j row w u t := by
  rw [Row.ok,Bool.and_eq_true] at ok
  obtain ⟨u,convert,wu⟩ := TemporalTypes.toDuration record ctx.clean ok.1
  obtain ⟨t,caught,ut⟩ := TemporalInvalid.caught (ctx.live.preserved wu)
  have ext := World.append wu ut
  have proto : (site v.family sub).op.proto = true := by cases sub <;> rfl
  exact ⟨u,t,ctx.saved.ready.method ctx.live proto,ctx.live.callable,
    TemporalInvalid.enters ctx.saved.ready _,ctx.saved.content,record,convert,
    ⟨Constrain.accepted _,Constrain.defaults _⟩,LargeShift.failed ok.2,caught,
    ⟨ctx.saved.keep ext,record.preserved ext⟩,ext⟩

end JsProof.Test262.TemporalLargeShift
