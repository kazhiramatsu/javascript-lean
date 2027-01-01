import JSourceDefineHistory

/-! Read-only own fields cannot be introduced as new fields. Observe
    the false result and unchanged heap in the Test262 Set model, and
    collect the TypeError from strict assignment independently of the
    restricted source profile, which accepts successful setup only. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 19000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global hiding Key
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor sampleClass methodEntry)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {l : E .t_object_loc} {key : E .t_string} {o : Object} {c m t : T}
  {v : Objects.Value} {str word : Text} {r : Getter}
  {out : E .t_out} {d : Option Descriptor}

open JsProof.Test262
open JsProof.Test262.StringExotic (Setup Assertion Subscript Program)
open JsProof.Test262.BoxedBrand (Receiver Family freshId World State)
variable {p : Setup} {a : Assertion} {x : Datum} {program : StringExotic.Program} {helpers : Bool}

variable {mode : Bool} {post : E .t_state}

variable {i : Nat} {desc : Descriptor}

theorem StringDefine.no_fresh (heap : StringGet.Heap st l o str) (valid : Text.Valid word)
    (seen : StringIndex.own str o (.string word) = some desc)
    (strict : E .t_bool) :
    ¬ StringDefine.Fresh cfg st cx l (HeapReplay.key valid) v strict post := by
  intro write
  have miss := (StringOwn.total heap.layout valid cfg cx none).mp
    ⟨_,write.1,(DataGet.empty heap.state.clean).2⟩
  cases miss.symm.trans seen

theorem StringDefine.readonly (made : StringExotic.Created str)
    (hit : StringIndex.own str (StringIndex.base (some 70) str) (.string word) = some desc)
    (call : Calls BoxedBrand.State) (value receiver : Objects.Value) :
    let world := StringExotic.heap str
    (∀ outcome, Objects.Set call world freshId (.string word) value receiver 3 outcome ↔
      outcome = (.normal false,world)) ∧
    strictSet call world freshId (.string word) value receiver 3 = some (.typeError,world) := by
  intro world
  have entry : (Receiver.string str).node.own (.string word) = some desc :=
    (made.exotic _).trans hit
  have found : search world freshId (.string word) 3 = some (some ⟨freshId,desc⟩) :=
    Search.run (.own made.lookup entry)
  have result : Objects.set call world freshId (.string word) value receiver 3 =
      some (.normal false,world) := by
    rw [Objects.set,found]
    rcases StringGet.intact made entry with rfl | ⟨u,rfl⟩ <;> rfl
  constructor
  · intro outcome
    rw [Objects.set_iff,result,Option.some.injEq,eq_comm]
  · rw [strictSet,result]
    rfl

theorem StringDefine.index (size : str.length ≤ Arrays.maxLength) (inside : i < str.length) :
    StringIndex.own str (StringIndex.base (some 70) str) (.string (ByteIndex.digits i)) =
      some (StringIndex.data str[i]) := by
  rw [StringIndex.own]
  change (match (StringIndex.base (some 70) str).own (Assign.indexKey i) with
    | some d => some d
    | none => StringIndex.property str (Assign.indexKey i)) = _
  rw [StringIndex.base_separate size _ i inside]
  exact (StringIndex.property_iff size).mpr ⟨i,inside,rfl,rfl⟩

theorem StringDefine.above (valid : Text.Valid str) (size : str.length ≤ Arrays.maxLength)
    (above : 2147483648 < i) (inside : i < str.length) (v : Objects.Value) :
    let heap := StringGet.allocate valid size
    let name := NumberInput.valid i
    let ptr := StringBox.pointer valid
    let initial := StringBox.final valid
    let key := HeapReplay.key name
    (∀ out, FreshDefine.Defines cfg initial cx ptr key v (StringDefine.throwing mode) out ↔
      out = F.out_ter_2 (heap.layout.ready.put name (.fresh v)) F.true_0) ∧
    (∀ post, ¬ StringDefine.Fresh cfg initial cx ptr key v (StringDefine.throwing mode) post) ∧
    (∀ call : Calls BoxedBrand.State, strictSet call (StringExotic.heap str) freshId
      (Assign.indexKey i) v (.object freshId) 3 = some (.typeError,StringExotic.heap str)) := by
  intro heap name ptr initial key
  have hit := StringDefine.index size inside
  refine ⟨fun _ => ?_,fun _ => StringDefine.no_fresh heap name hit _,fun call => ?_⟩
  · apply StringDefine.history heap rfl name (StringDefine.clean mode)
    rw [UniqueGet.answerAt]
    change (match (StringIndex.base (some 70) str).own (Assign.indexKey i) with
      | some d => some (some d)
      | none => IndexReport.answer str (ByteIndex.digits i)) = _
    rw [StringIndex.base_separate size _ i inside]
    exact IndexReport.beyond _ above
  · have made := StringExotic.created
      (StringDefine.receiver (p:=⟨true,str,none⟩) valid size)
    exact (StringDefine.readonly made hit call v (.object freshId)).2

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringDefine.no_fresh
#print axioms JsProof.JSCert.Source.StringDefine.readonly
#print axioms JsProof.JSCert.Source.StringDefine.index
#print axioms JsProof.JSCert.Source.StringDefine.above
