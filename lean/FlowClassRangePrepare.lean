import FlowClassRangeIndex

/-! Length capture precedes all argument coercions. None of these
    effects are repeated by the subsequent action list. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.RangeSchedule
open Objects
open Objects.ArrayRange (Action Request Ops Offset)
open ObjectEffect (Code next chain)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {ops : Ops S}

open Objects.ArrayRange (arg Copy)

def choose (m : Methods S Q R) (i n : Nat) (r : Request) : Code S Q R Schedule :=
  match r.method with
  | .atIndex =>
    next (m.edit.base.convert (arg r.args 0)) (atPosition m i n)
  | .withIndex =>
    next (m.edit.base.convert (arg r.args 0)) fun x =>
      replace m i n x (arg r.args 1)
  | .copyWithin =>
    next (m.edit.base.convert (arg r.args 0)) fun off =>
      interval m n (arg r.args 1) (arg r.args 2) fun start stop =>
        .copy i (Copy.make n (ArrayEdit.relative n off) start stop)
  | .fill =>
    interval m n (arg r.args 1) (arg r.args 2) fun start stop =>
      .fill i start (stop-start) (arg r.args 0)
  | .reverse => .done (.normal (.reverse i n))
  | .toReversed =>
    Coercion.transform (m.fresh n) (Outcome.map fun target => ArrayRange.Plan.reversed i target n)
  | .toSpliced => splice m i n ⟨.splice,r.receiver,r.args⟩

theorem choose_iff (ok : Models sys m ops) (i n r) :
    Implements sys (choose m i n r) (fun h => ArrayRange.choose ops h i n r) := by
  intro h a t
  dsimp only [choose,ArrayRange.choose]
  cases r.method with
  | atIndex =>
    exact chain (ok.edit.base.convert (arg r.args 0)) fun x => atPosition_iff ok i n x
  | withIndex =>
    exact chain (ok.edit.base.convert (arg r.args 0)) fun x => replace_iff ok i n x (arg r.args 1)
  | copyWithin =>
    exact chain (ok.edit.base.convert (arg r.args 0)) fun off =>
      interval_iff ok n (arg r.args 1) (arg r.args 2) fun start stop =>
        .copy i (Copy.make n (ArrayEdit.relative n off) start stop)
  | fill =>
    exact interval_iff ok n (arg r.args 1) (arg r.args 2) fun start stop =>
      .fill i start (stop-start) (arg r.args 0)
  | reverse => exact Implements.done (Objects.Completion.normal (ArrayRange.Plan.reverse i n))
  | toReversed =>
    exact ObjectEffect.map (ok.fresh n) (Outcome.map fun target => ArrayRange.Plan.reversed i target n)
  | toSpliced => exact splice_iff ok i n ⟨.splice,r.receiver,r.args⟩

def prepare (m : Methods S Q R) (r : Request) : Code S Q R Schedule :=
  next (IndexSearch.boxed m.edit.base r.receiver) fun i =>
  next (EditSchedule.measure m.edit i) fun len => choose m i (ArraySearch.toLength len) r

theorem prepare_iff (ok : Models sys m ops) (r) :
    Implements sys (prepare m r) (fun h => ArrayRange.prepare ops h r) :=
  chain (IndexSearch.boxed_iff ok.edit.base r.receiver) fun i =>
  chain (EditSchedule.measure_iff ok.edit i) fun len => choose_iff ok i (ArraySearch.toLength len) r

end JsProof.Flow.RangeSchedule
