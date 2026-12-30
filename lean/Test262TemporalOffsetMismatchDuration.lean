import Test262TemporalOffsetMismatchZoned

/-!
Duration.round reads largestUnit before relativeTo. Neither smallestUnit
nor the precision options are read after the rejection. Duration.total
stops before unit. A comparison first copies both operands.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOffsetMismatch
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRelativeReject (Method Operands)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo Part)
open TemporalRound (Held Created Point)
open GeneratorMeta (V key ascii)
open TemporalZoneBag (Civil)
open TemporalOffsetTypes (Home Entry)
open Objects.Temporal.OffsetMismatch (Fields Rejected denied)
variable {S : Type} {w t u z : World S} {r : Realm} {te : TypeErrorInfo}
  {b : Entry} {p : Program} {strict later : Bool} {v : V} {x y : Text} {opt : Option Text}
  {i j k : ObjectId} {m : Method} {a : Action} {fn : ObjectId} {obj : CivilBag}

open TemporalPrecision (Bag Seen)
open TemporalRelativeReject (Entered ReadMethod)
open TemporalInvalid (Caught)

def Mode.options (mode : Mode) (x : Text) : Bag :=
  .literal <| (.relativeTo,.primitive (.text x)) :: match mode with
  | .pair => []
  | .largest q => [(.largestUnit,.primitive (.text q))]
  | .smallest q => [(.smallestUnit,.primitive (.text q))]
  | .total q => [(.unit,.primitive (.text q))]

def Mode.first : Mode → V
  | .largest q => .primitive (.text q)
  | _ => .undef

def Mode.trace : Mode → List Options.Field
  | .largest _ | .smallest _ => [.largestUnit,.relativeTo]
  | _ => [.relativeTo]

variable {mode : Mode}

structure Access (w : World S) (i : ObjectId) (mode : Mode) (x : Text) : Prop where
  earlier : mode.method = .round → Seen w i (mode.options x) .largestUnit ∧
    (mode.options x).lookup .largestUnit = mode.first ∧ mode.valid = true
  value : Seen w i (mode.options x) .relativeTo
  input : (mode.options x).lookup .relativeTo = .primitive (.text x)
  conversion : ∃ f, OffsetMismatch.read x = some f ∧ Rejected f
  terminal : Options.Field.unit ∉ mode.trace ∧ Options.Field.smallestUnit ∉ mode.trace ∧
    Options.Field.roundingIncrement ∉ mode.trace ∧ Options.Field.roundingMode ∉ mode.trace

theorem access (h : Home r te fn b w)
    (node : w.heap.node k = some ((mode.options x).object r fn))
    (ok : mode.valid = true) (fail : invalid x = true) : Access w k mode x := by
  have see := TemporalPrecision.visible h.options node
  refine ⟨fun _ => ⟨see _,?_,ok⟩,see _,rfl,invalid_rejects fail,?_⟩
  · cases mode <;> rfl
  · cases mode <;> simp only [Mode.trace] <;> decide

structure DurationCall (strict : Bool) (r : Realm) (fn i j : ObjectId) (m : Method)
    (mode : Mode) (x : Text) (w z : World S) : Prop where
  method : mode.method = m
  held : Operands r w i j
  resolved : Resolved strict r m.site w
  member : ReadMethod r m i w
  run : ∃ t,
    Entered r m i j w.heap.nodes.length (w.push ((mode.options x).object r fn) none) t ∧
    Access t w.heap.nodes.length mode x ∧ Caught r t z

theorem durationCall (strict : Bool) (h : Home r te fn (.relative m) w) (pair : Operands r w i j)
    (align : mode.method = m) (ok : mode.valid = true) (fail : invalid x = true) :
    ∃ z, DurationCall strict r fn i j m mode x w z ∧ w.extendsHeap z := by
  have recv : ReadMethod r m i w := by
    intro proto
    have fam : m.site.family = .duration := by cases m <;> rfl
    exact TemporalInvalid.Ready.method (fam.symm ▸ pair.first.ready) h.global.site proto
  obtain ⟨_,node,_,wu⟩ := World.push_state w ((mode.options x).object r fn) none
  obtain ⟨t,entered,ut⟩ := TemporalRelativeReject.entered m w.heap.nodes.length (pair.more wu)
  have wt := World.append wu ut
  have live := h.keep wt
  obtain ⟨z,err,tz⟩ := TemporalInvalid.caught live.global.site
  exact ⟨_,⟨align,pair,resolve strict h,recv,t,entered,
    access live (ut.2 _ _ node).1 ok fail,err⟩,World.append wt tz⟩

end JsProof.Test262.TemporalOffsetMismatch
