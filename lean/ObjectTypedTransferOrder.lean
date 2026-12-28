import ObjectTypedTransferLaws

/-!
The receiver's slot and its live length have different observation
points. In particular an offset callback can detach the target, or
throw before any validation. Array-like length coercion still runs
for a positive infinite offset.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Transfer
open Values

open ArraySearch (truncate toLength)

variable {S : Type} {ops : Ops S} {ctx : Context} {h t u : Heap S}
  {dst src i n m : Nat} {x err : Value} {limit : Info}
  {start : Option Nat} {out : End S}

theorem inspect_iff {slots : Slots} {load : Observe} :
    inspect slots load i = some limit ↔
      ∃ view, slots i = some view ∧ (witness load i view).length = some limit.length ∧
        Species.big view.element = limit.big := by
  unfold inspect
  constructor
  · intro ok
    obtain ⟨v,found,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨j,read,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact ⟨v,found,read,rfl⟩
  · rintro ⟨v,found,read,same⟩
    refine Assign.bind_some_iff.mpr ⟨_,found,Assign.bind_some_iff.mpr ⟨_,read,?_⟩⟩
    rw [same];rfl

theorem rejected (bad : typed ops.has ctx.receiver = none) :
    Runs ctx ops h .start ⟨.require,.typeError,h⟩ := by
  refine .next (q:=.stop .require .typeError) ?_ .stop
  rw [Step,action,bad];exact ⟨rfl,rfl⟩

theorem initial (ok : typed ops.has ctx.receiver = some dst)
    (rest : Runs ctx ops h (.offset dst) out) : Runs ctx ops h .start out := by
  refine .next ?_ rest
  rw [Step,action,ok];exact ⟨rfl,rfl⟩

theorem offset_error (ok : typed ops.has ctx.receiver = some dst)
    (abrupt : ops.toNumber h ctx.offset = some (.throwValue err,t)) :
    Runs ctx ops h .start ⟨.offset,.thrown err,t⟩ :=
  initial ok (.next (q:=.stop .offset (.thrown err)) ⟨.throwValue err,abrupt,rfl⟩ .stop)

theorem offset_normal {d : Number} (ok : typed ops.has ctx.receiver = some dst)
    (converted : ops.toNumber h ctx.offset = some (.normal d,t))
    (rest : Runs ctx ops t (displacement dst (truncate d)) out) :
    Runs ctx ops h .start out :=
  initial ok (.next ⟨.normal d,converted,rfl⟩ rest)

theorem after_offset {d : Number} (ok : typed ops.has ctx.receiver = some dst)
    (converted : ops.toNumber h ctx.offset = some (.normal d,t))
    (offset : displacement dst (truncate d) = .target dst start)
    (detached : ops.info t dst = none) :
    Runs ctx ops h .start ⟨.target,.typeError,t⟩ := by
  refine offset_normal ok converted ?_
  rw [offset]
  refine .next (q:=.stop .target .typeError) ?_ .stop
  rw [Step,action,detached];exact ⟨rfl,rfl⟩

theorem target_live (live : ops.info h dst = some limit) :
    Step ctx ops h (.target dst start) h (.source dst limit start) := by
  rw [Step,action,live];exact ⟨rfl,rfl⟩

theorem bad_source (slot : typed ops.has ctx.source = some src)
    (detached : ops.info h src = none) :
    Runs ctx ops h (.source dst limit start) ⟨.source,.typeError,h⟩ := by
  refine .next (q:=.stop .source .typeError) ?_ .stop
  rw [Step,action,dispatch,slot];dsimp only;rw [detached];exact ⟨rfl,rfl⟩

theorem typed_source {size : Info} (slot : typed ops.has ctx.source = some src)
    (live : ops.info h src = some size) :
    Step ctx ops h (.source dst limit start) h
      (.range dst limit start (.typed src size.big) size.length) := by
  rw [Step,action,dispatch,slot];dsimp only;rw [live];exact ⟨rfl,rfl⟩

theorem typed_range {big : Bool} (large : n+m > limit.length) :
    Runs ctx ops h (.range dst limit (some m) (.typed src big) n)
      ⟨.range,.rangeError,h⟩ := by
  refine .next (q:=.stop .range .rangeError) ?_ .stop
  rw [Step,action,choose,ite_eq_left large];exact ⟨rfl,rfl⟩

theorem mismatch {big : Bool} (fits : n+m ≤ limit.length) (mixed : big ≠ limit.big) :
    Runs ctx ops h (.range dst limit (some m) (.typed src big) n)
      ⟨.kind,.typeError,h⟩ := by
  refine .next (q:=.stop .kind .typeError) ?_ .stop
  rw [Step,action,choose,ite_eq_right (Nat.not_lt_of_ge fits),ite_eq_right mixed]
  exact ⟨rfl,rfl⟩

theorem length_first {d : Number}
    (read : Get ops.calls h src Assign.lengthKey (.object src) h.nodes.length (.normal x,t))
    (converted : ops.toNumber t x = some (.normal d,u)) :
    Runs ctx ops h (.getLength dst limit none src) ⟨.range,.rangeError,u⟩ :=
  .next (q:=.length dst limit none src x) ⟨.normal x,read,rfl⟩
    (.next (q:=.range dst limit none (.ordinary src) (toLength (truncate d))) ⟨.normal d,converted,rfl⟩
      (.next (q:=.stop .range .rangeError) ⟨rfl,rfl⟩ .stop))

theorem interleaved
    (got : Get ops.calls h src (Assign.indexKey i) (.object src) h.nodes.length (.normal x,t))
    (set : ops.put t dst (m+i) x = some (.normal (),u)) :
    Step ctx ops h (.read dst m src i (n+1)) t (.put dst m src i n x) ∧
    Step ctx ops t (.put dst m src i n x) u (.read dst m src (i+1) n) :=
  ⟨⟨.normal x,got,rfl⟩,⟨.normal (),set,rfl⟩⟩

theorem write_throws
    (got : Get ops.calls h src (Assign.indexKey i) (.object src) h.nodes.length (.normal x,t))
    (boom : ops.put t dst (m+i) x = some (.throwValue err,u)) :
    Runs ctx ops h (.read dst m src i (n+1)) ⟨.put i,.thrown err,u⟩ :=
  .next (q:=.put dst m src i n x) ⟨.normal x,got,rfl⟩
    (.next (q:=.stop (.put i) (.thrown err)) ⟨.throwValue err,boom,rfl⟩ .stop)

end JsProof.Objects.TypedArrays.Transfer
