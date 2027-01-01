import JSourceCopyPut

/-! A list of *observations*, indexed by the initial and final heap.
    Trace is defined without inspecting the wrapper or even knowing
    which string it contains. Every node requires both a Get and a
    successful Put to the same destination at the translated index. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Objects Values
open JsProof.Test262
open Objects.TypedArrays.Transfer
open TypedSetPrimitive (Task Memory)
open TypedArrayFamily (Family)
open TypedArrayStates (targetId)
open ArraySearch (truncate toLength)
open Assign (lengthKey indexKey)

open TypedSetPrimitive (ops)
variable {k : Family} {a : Task} {str : Text} {d : StringCopy.Plan}
  {z h t : Memory} {o : Object} {i index len : Nat}

variable {start src : Nat} {seen other : Text}

inductive StringCopy.Trace (k : Family) (len start src : Nat) :
    Nat → Text → Memory → Memory → Prop where
  | done {i : Nat} {h : Memory} : Trace k len start src i [] h h
  | next {i u : Nat} {seen : Text} {h t z : Memory} :
      Get (ops k len).calls h src (indexKey i) (.object src) h.nodes.length
        (.normal (.primitive (.text [u])),h) →
      (ops k len).put h targetId (start+i) (.primitive (.text [u])) = some (.normal (),t) →
      Trace k len start src (i+1) seen t z →
      Trace k len start src i (u::seen) h z

theorem StringCopy.Trace.replay (ctx : Context)
    (events : StringCopy.Trace k len start src i seen h z) :
    StringCopy.Done ctx (ops k len) h (.read targetId start src i seen.length) z := by
  induction events with
  | done =>
    exact Runs.next (q:=.stop .result .normal) ⟨rfl,rfl⟩ .stop
  | @next i u seen h t _ get put _ tail =>
    apply Runs.next (t:=h) (q:=.put targetId start src i seen.length (.primitive (.text [u])))
    · exact ⟨.normal (.primitive (.text [u])),get,rfl⟩
    exact Runs.next ⟨.normal (),put,rfl⟩ tail

theorem StringCopy.Trace.unique
    (events : StringCopy.Trace k len start src i seen h z)
    (more : StringCopy.Trace k len start src i other h t)
    (count : seen.length = other.length) : seen = other ∧ z = t := by
  induction events generalizing other t with
  | done =>
    cases more with
    | done => exact ⟨rfl,rfl⟩
    | next => cases count
  | next get put _ ih =>
    cases more with
    | done => cases count
    | next read set tail =>
      have units := Option.some.inj ((get_iff.mp get).symm.trans (get_iff.mp read))
      cases units
      cases Option.some.inj (put.symm.trans set)
      obtain ⟨rfl,rfl⟩ := ih tail (Nat.succ.inj count)
      exact ⟨rfl,rfl⟩

theorem StringCopy.Begins.prepend (begins : StringCopy.Begins a k str d o start)
    (events : StringCopy.Trace k a.before.length start d.src 0 seen d.boxed z)
    (count : seen.length = str.length) :
    StringCopy.Done a.context (ops k a.before.length) TypedSetPrimitive.initial .start z := by
  have layout := StringCopy.inspected begins.prior
  have small : str.length ≤ ArraySearch.limit :=
    Nat.le_trans (StringBox.domain begins.wrapper).size (by decide)
  have fit : ¬ str.length + start > d.limit.length := by
    rw [layout.2.2]
    exact Nat.not_lt_of_ge begins.fit
  let n := Number.ofNat str.length
  apply StringCopy.Opened.prepend begins.prior
  apply Runs.next (t:=d.boxed) (q:=.length d.dst d.limit d.offset d.src (.primitive (.number n)))
  · exact ⟨.normal (.primitive (.number n)),StringCopy.length_get begins.wrapper _,rfl⟩
  apply Runs.next (t:=d.boxed) (q:=.range d.dst d.limit d.offset (.ordinary d.src) str.length)
  · exact ⟨.normal n,StringCopy.number _ _ _ n,congrArg
      (Frame.range d.dst d.limit d.offset (.ordinary d.src)) (ArraySearch.length_nat small).symm⟩
  apply Runs.next _ (StringCopy.Trace.replay _ events)
  rw [Step,action,begins.atOffset,TypedArrays.Transfer.choose,ite_eq_right fit,layout.1,count]
  exact ⟨rfl,rfl⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringCopy.Trace.replay
#print axioms JsProof.JSCert.Source.StringCopy.Trace.unique
#print axioms JsProof.JSCert.Source.StringCopy.Begins.prepend
