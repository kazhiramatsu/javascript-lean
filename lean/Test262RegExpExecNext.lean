import Test262RegExpExecApply

/-! A normal next call returns a fresh iterator result. A user-supplied
exec result is the same object on the way out. Generator state and own
property reads do not rely on the comparison supplied by an assertion. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpActions
open Objects
open StringScripts (World State getter)
open RegExpWord (generatorId)
open RegExpExec (Phase Ops)

def value : Option ObjectId → Objects.Value
  | none => .undef
  | some i => .object i

structure Reply where
  result : Option ObjectId
  phase : Phase
  id : ObjectId
  heap : World

def wrap (x : Input) (o : Option ObjectId) (h : World) : Reply :=
  let (j,t) := IteratorResult.create h 0 (value o) o.isNone
  ⟨o,RegExpExec.continuation x.request (.normal o),j,t⟩

def next (ops : Ops State) (x : Input) (phase : Phase) (h : World) : Option Reply := do
  let t ← StringTrim.locate advanceSite h (.object generatorId)
  let (.normal o,u) ← RegExpExec.request ops x.request t phase | none
  return wrap x o u

structure Returned (ops : Ops State) (x : Input) (phase : Phase) (h : World)
    (r : Reply) : Prop where
  validated : IteratorObjects.accepts generatorId (.object generatorId) = true
  applied : ∃ t u, StringMethodLoan.Resolved advanceSite h (.object generatorId) t ∧
    RegExpExec.Requested ops x.request t phase (.normal r.result,u) ∧
    IteratorResult.Created u 0 (value r.result) r.result.isNone r.id r.heap
  captured : r.phase = RegExpExec.continuation x.request (.normal r.result)

theorem returned (ok : next ops x phase h = some r) : Returned ops x phase h r := by
  obtain ⟨t,lookup,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨c,u⟩,req,rest⟩ := Assign.bind_some_iff.mp rest
  cases c with
  | typeError | throwValue => cases rest
  | normal o =>
    cases rest
    exact ⟨IteratorObjects.accepts_iff.mpr rfl,
      ⟨t,u,StringTrim.located lookup,RegExpExec.request_iff.mp req,IteratorResult.created u 0
        (value o) o.isNone⟩,rfl⟩

def Reply.check (r : Reply) (expected : Option ObjectId) (done : Bool) : Bool :=
  decide (r.result = expected) && decide (r.result.isNone = done)

structure Observed (r : Reply) (expected : Option ObjectId) (done : Bool) : Prop where
  result : r.result = expected
  exhausted : r.result.isNone = done
  valueRead : Get getter r.heap r.id IteratorResult.valueKey (.object r.id) 1
    (.normal (value expected),r.heap)
  doneRead : Get getter r.heap r.id IteratorResult.doneKey (.object r.id) 1
    (.normal (.primitive (.flag done)),r.heap)

theorem Returned.observed (ran : Returned ops x phase h r)
    (ok : r.check expected done = true) : Observed r expected done := by
  obtain ⟨eq,check⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,_,_,_,fresh⟩ := ran.applied
  have a := of_decide_eq_true eq
  have b := of_decide_eq_true check
  subst expected done
  exact ⟨rfl,rfl,(fresh.reads getter).1,(fresh.reads getter).2⟩

theorem Returned.done (ran : Returned ops x phase h r)
    (seen : Observed r expected true) : r.phase = .completed := by
  have noneMatched : r.result = none := Option.isNone_iff_eq_none.mp seen.exhausted
  rw [ran.captured,noneMatched]
  rfl

end JsProof.Test262.RegExpActions
