import JSourceCopyTrace

/-! Invert the read/put suffix. Re-establish the fixed wrapper lookup
    after every update to the receiver's log. -/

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

variable {start : Nat}

theorem StringCopy.unit_get (box : StringBox.Wrapper d.before str d.src d.boxed o)
    (node : h.node d.src = some o)
    (call : Calls TypedSetPrimitive.State) (hit : i < str.length) :
    Get call h d.src (indexKey i) (.object d.src) h.nodes.length
      (.normal (.primitive (.text [str[i]])),h) := by
  obtain ⟨_,fuel⟩ := StringCopy.has_fuel node
  rw [fuel]
  have size := (StringBox.domain box).size
  have own : o.own (indexKey i) = some (StringIndex.data str[i]) := by
    rw [StringBox.modern box,StringIndex.own,StringIndex.base_separate size _ i hit]
    exact (StringIndex.property_iff size).mpr ⟨_,hit,rfl,rfl⟩
  exact ⟨_,.own node own,.data⟩

theorem StringCopy.walk (box : StringBox.Wrapper d.before str d.src d.boxed o)
    {ctx : Context} {remaining : Nat}
    (size : i + remaining = str.length) (node : h.node d.src = some o)
    (live : h.extra.detached = false)
    (run : StringCopy.Done ctx (ops k len) h (.read targetId start d.src i remaining) z) :
    StringCopy.Trace k len start d.src i (str.drop i) h z := by
  induction remaining generalizing h i with
  | zero =>
    have done := StringCopy.jump (q:=.stop .result .normal) rfl rfl run
    have eq := (StringCopy.finished done).2.2
    rw [← eq,show i = str.length from size,List.drop_length]
    exact .done
  | succ m ih =>
    have hit : i < str.length := size ▸ Nat.lt_add_of_pos_right (Nat.succ_pos _)
    have smaller : (i+1) + m = str.length := by
      rw [Nat.add_assoc,Nat.add_comm 1]
      exact size
    let v : Objects.Value := .primitive (.text [str[i]])
    have get := StringCopy.unit_get box node (ops k len).calls hit
    have read := StringCopy.known (op:=.get d.src (indexKey i))
      (phase:=.get i) (k:=.put targetId start d.src i m) (x:=v) (t:=h) rfl rfl get run
    obtain ⟨⟨⟩,t,put,tail⟩ := StringCopy.performed
      (op:=.put targetId (start+i) v) (phase:=.put i)
      (k:=fun _ => .read targetId start d.src (i+1) m) rfl rfl read
    rw [List.drop_eq_getElem_cons hit]
    obtain ⟨_,_,rfl⟩ := StringCopy.recover (k:=k) (len:=len) (i:=start+i)
      (u:=str[i]) (t:=t) live put
    exact .next get put (ih smaller node live tail)

theorem StringCopy.Begins.walk (begins : StringCopy.Begins a k str d o start)
    (run : StringCopy.Done a.context (ops k a.before.length) d.boxed
      (.read d.dst start d.src 0 str.length) z) :
    StringCopy.Trace k a.before.length start d.src 0 str d.boxed z := by
  obtain ⟨dst,live,_⟩ := StringCopy.inspected begins.prior
  rw [dst] at run
  have saved : d.boxed.extra.detached = false := by
    rw [begins.wrapper.saved]
    exact live
  exact StringCopy.walk begins.wrapper (Nat.zero_add _) begins.wrapper.node saved run

theorem StringCopy.read_iff (source : a.source = .primitive (.text str)) :
    StringCopy.Done a.context (ops k a.before.length) TypedSetPrimitive.initial .start z ↔
    ∃ d o start, StringCopy.Begins a k str d o start ∧
      StringCopy.Trace k a.before.length start d.src 0 str d.boxed z := by
  constructor
  · intro run
    obtain ⟨d,o,start,begins,tail⟩ := StringCopy.begin source run
    exact ⟨d,o,start,begins,begins.walk tail⟩
  rintro ⟨d,o,start,begins,events⟩
  exact begins.prepend events rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringCopy.unit_get
#print axioms JsProof.JSCert.Source.StringCopy.walk
#print axioms JsProof.JSCert.Source.StringCopy.Begins.walk
#print axioms JsProof.JSCert.Source.StringCopy.read_iff
