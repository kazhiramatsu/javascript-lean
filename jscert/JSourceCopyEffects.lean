import JSourceCopyWalk

/-! Locate a read followed by a write at every observed position.
    The heap includes the actual receiver's edit log in reverse order.
    Dropping later edits recovers the log immediately after each Put. -/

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

open TypedSetStore (recordEdit)
variable {start src : Nat} {seen : Text}

theorem StringCopy.Trace.frame (live : h.extra.detached = false)
    (trace : StringCopy.Trace k len start src i seen h z) :
    z.nodes = h.nodes ∧ z.extra.detached = false ∧ z.extra.data = h.extra.data ∧
    z.extra.edits.length = h.extra.edits.length + seen.length ∧
    z.extra.edits.drop seen.length = h.extra.edits := by
  induction trace with
  | done => exact ⟨rfl,live,rfl,rfl,rfl⟩
  | @next i u seen h t z _ set _ ih =>
    obtain ⟨v,_,rfl⟩ := StringCopy.recover live set
    obtain ⟨node,alive,data,size,edits⟩ := ih live
    refine ⟨node,alive,data,?_,?_⟩
    · rw [size,List.length_cons]
      exact Nat.succ_add h.extra.edits.length seen.length
    rw [List.length_cons,← List.drop_drop,edits]
    rfl

def StringCopy.Change (k : Family) (len start src index u later : Nat) (h z : Memory) : Prop :=
  ∃ before after val, before.nodes = h.nodes ∧ before.extra.data = h.extra.data ∧
    before.extra.detached = false ∧
    Get (ops k len).calls before src (indexKey index) (.object src) before.nodes.length
      (.normal (.primitive (.text [u])),before) ∧
    (ops k len).put before targetId (start+index) (.primitive (.text [u])) =
      some (.normal (),after) ∧
    StringCopy.Scalar k u val ∧ after = recordEdit before ⟨start+index,val,val⟩ ∧
    z.extra.edits.drop later = after.extra.edits

theorem StringCopy.Trace.change (live : h.extra.detached = false)
    (trace : StringCopy.Trace k len start src i seen h z) (j : Nat) (hit : j < seen.length) :
    StringCopy.Change k len start src (i+j) seen[j] (seen.drop (j+1)).length h z := by
  induction trace generalizing j with
  | done => cases hit
  | @next i u seen h t z get set rest ih =>
    obtain ⟨v,cast,rfl⟩ := StringCopy.recover live set
    cases j with
    | zero =>
      exact ⟨h,_,v,rfl,rfl,live,get,set,cast,rfl,(rest.frame (h:=recordEdit h ⟨start+i,v,v⟩) live).2.2.2.2⟩
    | succ j =>
      rw [show i + (j+1) = i + 1 + j by rw [Nat.add_assoc i 1, Nat.add_comm 1]]
      exact ih live j (Nat.lt_of_succ_lt_succ hit)

theorem StringCopy.Begins.live (begins : StringCopy.Begins a k str d o start) :
    d.boxed.extra.detached = false := by
  rw [begins.wrapper.saved]
  exact (StringCopy.inspected begins.prior).2.1

theorem StringCopy.Begins.identify (begins : StringCopy.Begins a k str d o start)
    (events : StringCopy.Trace k a.before.length start d.src 0 seen d.boxed z)
    (count : seen.length = str.length) : seen = str := by
  have run := events.replay a.context
  rw [count,← (StringCopy.inspected begins.prior).1] at run
  exact (events.unique (begins.walk run) count).1

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringCopy.Trace.frame
#print axioms JsProof.JSCert.Source.StringCopy.Trace.change
#print axioms JsProof.JSCert.Source.StringCopy.Begins.live
#print axioms JsProof.JSCert.Source.StringCopy.Begins.identify
