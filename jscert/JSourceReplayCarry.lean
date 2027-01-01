import JSourceReplayDefine

/-! Carry the indexed or missing branch through an unrelated field
edit. All later assertions use one shared post-state. The ordinary
branch for the edited field was proved separately in ReplayWrite. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total Restore

open Values
open JsProof.Test262.StringExotic
open JsProof.Test262.BoxedBrand (Receiver Family freshId State World)


open Typed.Total.Heap
variable {p : Setup} {u k : Text} {s : E .t_state} {l : E .t_object_loc}
  {o : Object} {a : Assertion} {v : Datum} {d : Option Descriptor}

def StringReplay.covered (k : Text) :=
  StringReplay.valid k && decide (Key.string k ≠ Assign.lengthKey) &&
    match StringIndex.index (.string k) with
    | none => StringReplay.different k
    | some i => StringReplay.canonical i

theorem StringReplay.word (ok : StringReplay.covered k = true) : Text.Valid k :=
  (StringReplay.valid_iff _).mp ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp ok).1).1

theorem StringReplay.primal (made : Created p.text) (sep : StringReplay.Separate p k)
    (ok : StringReplay.covered k = true) (seen : StringReplay.Seen p a k v d) :
    StringIndex.property p.text (.string k) = d := by
  have ne := of_decide_eq_true ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp ok).1).2
  have base : (StringIndex.base (some Family.string.proto) p.text).own (.string k) = none := by
    change (if Key.string k = Assign.lengthKey then some _ else none) = _
    exact ite_eq_right ne
  have old : (Receiver.string p.text).node.own (.string k) = StringIndex.property p.text (.string k) := by
    rw [made.exotic,StringIndex.own,base]
  obtain ⟨current,h,found⟩ := seen.descriptor
  rw [Setup.after] at h
  cases w : p.write with
  | none =>
    rw [w] at h
    have eq := Option.some.inj (h.symm.trans made.lookup)
    rw [eq,old] at found
    exact found
  | some x =>
    obtain ⟨key,value⟩ := x
    rw [w] at h
    have live := Heap.node_setNode made.lookup
      ((Receiver.string p.text).node.put (.string key) (.fresh (.primitive value)))
    have eq := Option.some.inj (h.symm.trans live)
    have apart : Key.string k ≠ .string key := fun e => sep key value w (Key.string.inj e)
    rw [eq,Object.own_put_other _ apart,old] at found
    exact found

theorem StringReplay.primitive {c m : T} (r : HeapReplay.Ready s l o c m)
    (good : Text.Valid u) (slotEq : slot (record o c m) "object_prim_value_" = present (units u)) :
    holds (F.object_prim_value_3 s l (ByteIndex.asString u good)) := by
  have t : (F.value_prim_1 (F.prim_string_1 (ByteIndex.asString u good))).val = units u := by
    change op {} "value_prim" [op {} "prim_string" [units u]] = _
    have p : Payload (units u) := payload_literal (.text _)
    rw [p.prim_string,p.value_prim]
  change op {} "object_prim_value" [s.val,l.val,
    (F.value_prim_1 (F.prim_string_1 (ByteIndex.asString u good))).val] = yes
  rw [t]
  have step : compute {} "object_prim_value" [s.val,l.val,units u] =
      some (flag (slot (getObj s.val l.val) "object_prim_value_" == present (units u))) := by rfl
  have routeEq : route "object_prim_value" 3 = some ("object_prim_value",3,"compute") :=
    by decide +kernel
  rw [HeapReplay.holds_iff routeEq step,r.found,slotEq,T.beq_iff]
  exact ⟨by simp [r.state,r.pointer,units,T.ok],rfl⟩

theorem StringReplay.carry (valid : Text.Valid u)
    (ready : HeapReplay.Ready s l o sampleClass.val (StringReplay.methods u))
    (ok : StringReplay.covered k = true) (absent : o.own (.string k) = none)
    (natural : StringIndex.property u (.string k) = d) :
    StringReplay.LookupAt s l k d := by
  have method : holds (F.object_method_4 F.object_get_own_prop__0 s l
      F.builtin_get_own_prop_string_0) := ready.method rfl rfl rfl
  have word := StringReplay.word ok
  have empty := (ready.property_iff word none).mpr absent
  have supported := ((Bool.and_eq_true ..).mp ok).2
  cases index : StringIndex.index (.string k) with
  | none =>
    rw [index] at supported
    rw [StringIndex.property,index] at natural
    have missing : none = d := natural
    subst d
    exact StringReplay.absence_at word supported ready.state method empty
  | some i =>
    rw [index] at supported
    have arith := (StringReplay.canonical_iff i).mp supported
    have key := (StringIndex.index_iff.mp index).2
    have wordEq : k = ByteIndex.digits i := Key.string.inj key
    have spelling : (ByteIndex.spelling i).val = units k := by rw [wordEq,ByteIndex.key arith]
    have asKey : ByteIndex.spelling i = HeapReplay.key word := Subtype.ext spelling
    rw [key] at natural
    have matched := ByteIndex.replay valid (ByteIndex.small arith) natural
    have missing : holds (F.object_property_4 s l (ByteIndex.spelling i) F.None_0) := by
      rw [asKey]
      exact empty
    intro cfg cx
    obtain ⟨_,out,proof⟩ := matched.lookup arith cfg cx ready.state method missing
      (StringReplay.primitive ready valid rfl)
    exact ⟨_,out,spelling,proof⟩

theorem StringReplay.fresh {s : Text} (good : Text.Valid s)
    (ok : StringReplay.covered k = true) (missing : StringIndex.property s (.string k) = none) :
    StringReplay.Lookup s k none :=
  ⟨good,ByteIndex.allocated s good,
    StringReplay.carry good (StringReplay.ready s good) ok rfl missing⟩


end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringReplay.word
#print axioms JsProof.JSCert.Source.StringReplay.primal
#print axioms JsProof.JSCert.Source.StringReplay.primitive
#print axioms JsProof.JSCert.Source.StringReplay.carry
#print axioms JsProof.JSCert.Source.StringReplay.fresh
