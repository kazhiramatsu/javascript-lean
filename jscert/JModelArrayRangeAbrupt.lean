import JModelArrayChanges
import Test262ArrayRangeAbrupt

/-!
The frozen receiver executes zero actions and returns that receiver.
A moving or filling call fails during the only scheduled action.
The prepended case keeps the separate edit semantics of unshift.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.RangeFault
open Test262 Test262.ArrayRangeAbrupt
open GeneratorMeta (key)
open IteratorCells (Memory Elements literal)
open IteratorCells.Id (source)
open ArrayThis (methodId)
variable {h t : Memory} {receiver : Receiver} {name : String} {id : Nat}
  {request : Objects.ArrayRange.Request} {expected : ArrayRangeAbrupt.Error} {out : Reply}

def Blocked (h : Memory) (r : Receiver) (name : String) (id : Nat)
    (request : Objects.ArrayRange.Request) (expected : ArrayRangeAbrupt.Error) (out : Reply) :=
  ∃ t, Installed (h.setNode source r.target) r.effect t ∧ ArrayEdge.resolved t name id = true ∧
    RangeWalk.Applied (ops r.effect) t request 1 out ∧ expected.Observed out

theorem blocked_iff : Blocked h receiver name id request expected out ↔
    Completed h receiver name id request expected out :=
  exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr RangeWalk.applied_iff Iff.rfl

theorem single (bad : Blocked h receiver name id request expected out) :
    ∃ t plan u raw act, Installed (h.setNode source receiver.target) receiver.effect t ∧
      RangeWalk.Ready (ops receiver.effect) t request plan u ∧ plan.script = [act] ∧
      Objects.Outcome.map (fun _ => plan.answer) raw = out ∧
      raw.1 ≠ .normal () ∧ (∀ rest, RangeWalk.Run (ops receiver.effect) u (act :: rest) raw) := by
  obtain ⟨t,start,_,⟨p,u,⟨status,live⟩,ready,size,steps,rfl,fail⟩,_,observed⟩ := bad
  have abrupt : status ≠ .normal () := by
    intro eq
    cases eq
    cases expected <;> cases observed
  obtain ⟨pre,act,rest,heap,order,done,_,after⟩ := fail abrupt
  rw [order,List.length_append,List.length_cons,Nat.add_succ] at size
  have zero := Nat.eq_zero_of_add_eq_zero_right (Nat.succ.inj size)
  have first := Nat.eq_zero_of_add_eq_zero_left (Nat.succ.inj size)
  cases List.eq_nil_of_length_eq_zero first
  cases List.eq_nil_of_length_eq_zero zero
  exact ⟨t,p,u,⟨status,live⟩,act,start,ready,order,rfl,abrupt,after⟩

def FrozenNoop (xs : Elements) (name : String) (fn : Nat) (method : Objects.ArrayRange.Method)
    (args : List Objects.Value) (u : Memory) :=
  let before := initial.setNode introArray (literal xs)
  ∃ t, Objects.Integrity.Runs Objects.Integrity.ordinary before introArray (.set .frozen)
          (.normal true,t) ∧
    Objects.Get IteratorCells.invoke t introArray (key name) (.object introArray)
        t.nodes.length (.normal (.object fn),t) ∧
    (∃ plan, RangeWalk.Ready ArrayBorrow.ops t ⟨method,.object introArray,args⟩ plan u ∧
      plan.script = [] ∧ plan.answer = .object introArray) ∧ u.extra.bad = false

theorem frozen_iff {xs fn method args} :
    FrozenNoop xs name fn method args t ↔ Frozen xs name fn method args t := by
  refine exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨p,ready,empty,ans⟩
    refine ⟨p,t,(.normal (),t),RangeWalk.ready_iff.mp ready,?_,?_,?_⟩
    · rw [empty]; rfl
    · rw [empty]; exact .done
    · rw [ans]; rfl
  · intro hit
    obtain ⟨p,u,ready,empty,eq⟩ := no_actions hit
    have same := Prod.mk.inj eq
    cases same.2
    exact ⟨p,RangeWalk.ready_iff.mpr ready,empty,(Objects.Completion.normal.inj same.1).symm⟩

def Denial (d : Values.Datum) (t : Memory) :=
  ArrayEdge.resolved readonly "unshift" unshiftId = true ∧ t.extra.bad = false ∧
    ∃ n, ArrayActions.Rejected ArrayBorrow.ops.edit readonly (adding d) n t

theorem denial_iff {d} : Denial d t ↔ Denied d t :=
  and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ => ArrayActions.rejected_iff

def Seen : ArrayRangeAbrupt.Program → Prop
  | .moving m => ∃ out, Blocked initial m.receiver "copyWithin" methodId
      (copy m.receiver m.target m.fromIndex) m.error out
  | .filling d o expected => ∃ h out, FrozenNoop [] "fill" fillId .fill [.primitive d] h ∧
      Blocked h o "fill" fillId (fill o) expected out
  | .reverse d => ∃ u, FrozenNoop [some d] "reverse" reverseId .reverse [] u
  | .prepend d => ∃ u, Denial d u

theorem seen_iff {p} : Seen p ↔ Passed p := by
  cases p with
  | moving => exact exists_congr fun _ => blocked_iff
  | filling => exact exists_congr fun _ => exists_congr fun _ => and_congr frozen_iff blocked_iff
  | reverse => exact exists_congr fun _ => frozen_iff
  | prepend => exact exists_congr fun _ => denial_iff

theorem file {W Q R : Type} {sys : Flow.System W Q R} {s : W} {mode : Bool} {src : String} :
    Pass mode src ↔ Accepted sys s lexAll parse mode src Seen :=
  Series.file fun _ => seen_iff.symm

end JsProof.JSCert.Registered.RangeFault
