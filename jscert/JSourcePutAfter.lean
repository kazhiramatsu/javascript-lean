import JSourcePutSource

/-! Compose a non-strict rejected write with the following read.
    Both operations use the identical receiver address and property
    name. On a strict write there is no normal continuation. -/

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

variable {old : Descriptor} {i : Nat}


variable {base : Objects.Value} {enum conf : Bool}

theorem StringPut.no_continuation (valid : Text.Valid str) (size : str.length ≤ Arrays.maxLength)
    (name : Text.Valid word)
    (hit : StringIndex.own str (StringIndex.base (some 70) str) (.string word) = some old)
    (attempt : StringPut.Run cfg (StringBox.final valid) cx (StringBox.pointer valid)
      (HeapReplay.key name) v true out) (s y : T) :
    out.val ≠ normalOut s y := by
  have exactOut := (StringPut.closed valid size name hit).mp attempt
  have thrown : out.val = done (TypeErrorBox.outHeap (StringBox.final valid) 2)
      (Concrete.result "throw" (Total.Heap.address 2)) :=
    (congrArg Subtype.val exactOut).trans (StringReject.strict (StringGet.allocate valid size))
  intro normal
  have tag := congrArg (fun t => ((t.atN 1).atN 0).tag) (normal.symm.trans thrown)
  change ("restype_normal" : String) = "restype_throw" at tag
  contradiction

theorem StringPut.preserved (valid : Text.Valid str) (size : str.length ≤ Arrays.maxLength)
    (name : Text.Valid word)
    (hit : StringIndex.own str (StringIndex.base (some 70) str) (.string word) =
      some (.data base false enum conf))
    (attempt : StringPut.Run cfg (StringBox.final valid) cx (StringBox.pointer valid)
      (HeapReplay.key name) v false out)
    (next : out.val = normalOut post.val emptyRV)
    (call : Calls BoxedBrand.State) :
    let world := StringExotic.heap str
    let ptr := StringBox.pointer valid
    let key := HeapReplay.key name
    post = StringBox.final valid ∧
    (∀ result, StringGet.Call cfg (.expr post cx (F.spec_object_get_2 ptr key) result) ↔
      result.val = normalOut post.val (.val base)) ∧
    (∀ result, Objects.Get call world freshId (.string word) (.object freshId) 3 result ↔
      result = (.normal base,world)) := by
  intro world ptr key
  have returned : out.val = normalOut (StringBox.final valid).val emptyRV :=
    ((StringPut.compare valid size name hit call).mp attempt).2
  have same : post = StringBox.final valid :=
    Subtype.ext (pair_args (T.node.inj (next.symm.trans returned)).2).1
  subst post
  have made := StringReject.created valid size
  have entry : (Receiver.string str).node.own (.string word) = some (.data base false enum conf) :=
    (made.exotic _).trans hit
  have found : search world freshId (.string word) 3 =
      some (some ⟨freshId,.data base false enum conf⟩) := Search.run (.own made.lookup entry)
  refine ⟨rfl,fun _ => StringGet.iff (StringGet.allocate valid size) name hit
    (fun h => nomatch h) .data,?_⟩
  intro result
  rw [Objects.get_iff,Objects.get,found]
  exact ⟨fun eq => (Option.some.inj eq).symm,fun eq => by rw [eq]; rfl⟩

theorem StringPut.later (valid : Text.Valid str) (size : str.length ≤ Arrays.maxLength)
    (name : Text.Valid word)
    (hit : StringIndex.own str (StringIndex.base (some 70) str) (.string word) =
      some (.data base false enum conf))
    (v : Objects.Value) (cfg : Input) (cx : E .t_execution_ctx) :
    let st := StringBox.final valid
    let ptr := StringBox.pointer valid
    let key := HeapReplay.key name
    StringPut.Run cfg st cx ptr key v false (F.out_void_1 st) ∧
    StringGet.Call cfg (.expr st cx (F.spec_object_get_2 ptr key) (StringGet.done st base)) ∧
    (∀ call : Calls BoxedBrand.State,
      let world := StringExotic.heap str
      Objects.Set call world freshId (.string word) v (.object freshId) 3 (.normal false,world) ∧
      Objects.Get call world freshId (.string word) (.object freshId) 3 (.normal base,world)) := by
  intro st ptr key
  have heap := StringGet.allocate valid size
  have run : StringPut.Run cfg st cx ptr key v false (F.out_void_1 st) :=
    (StringPut.closed valid size name hit).mpr rfl
  refine ⟨run,.get (StringGet.returns heap name hit (fun h => nomatch h) .data cfg cx),
    fun call => ⟨((StringPut.compare valid size name hit call).mp run).1,?_⟩⟩
  exact ((StringPut.preserved valid size name hit run (void_result heap.state) call).2.2 _).mpr rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringPut.no_continuation
#print axioms JsProof.JSCert.Source.StringPut.preserved
#print axioms JsProof.JSCert.Source.StringPut.later
