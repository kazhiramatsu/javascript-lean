import JSourceDefineReadonly

/-! Obtain the same successful Set on every callback implementation
    and retain the ordinary object and descriptor in the modern heap.
    The other direction recovers the typed steps from the actual Set. -/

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


theorem StringDefine.set_all (f : StringDefine.Frame cfg cx mode p post l)
    (h : p.write = some (word,x)) (call : Calls BoxedBrand.State) :
    let world := StringExotic.heap p.text
    (∀ outcome, Objects.Set call world freshId (.string word) (.primitive x)
      (.object freshId) 3 outcome ↔ outcome = (.normal true,p.after)) ∧
    strictSet call world freshId (.string word) (.primitive x) (.object freshId) 3 =
      some (.normal (.primitive x),p.after) ∧
    ∃ o, p.after.node freshId = some o ∧
      o.own (.string word) = some (.fresh (.primitive x)) := by
  intro world
  have stored := (StringDefine.to_read f).stored
  rw [Setup.Stored,h] at stored
  obtain ⟨_,_,all,found⟩ := stored
  have ok := Objects.set_iff.mp (all call)
  refine ⟨fun _ => ?_,?_,found⟩
  · rw [Objects.set_iff,ok,Option.some.injEq,eq_comm]
  · rw [strictSet,ok]
    rfl

theorem StringDefine.of_set (cfg : Input) (cx : E .t_execution_ctx) (mode : Bool)
    (made : StringExotic.Created p.text) (h : p.write = some (word,x))
    (obj : p.construct = true) (licensed : DescriptorScripts.freshField word = true)
    (name : Text.Valid word)
    (call : Calls BoxedBrand.State) {world : World}
    (success : Objects.Set call (StringExotic.heap p.text) freshId (.string word)
      (.primitive x) (.object freshId) 3 (.normal true,world)) :
    let heap := StringGet.allocate made.valid made.size
    let written := heap.layout.ready.put name (.fresh (.primitive x))
    world = p.after ∧ StringDefine.Frame cfg cx mode p written (StringBox.pointer made.valid) := by
  intro heap written
  have missing : StringIndex.own p.text (StringIndex.base (some 70) p.text) (.string word) = none := by
    cases seen : StringIndex.own p.text (StringIndex.base (some 70) p.text) (.string word) with
    | none => rfl
    | some =>
      have bad := (StringDefine.readonly made seen call (.primitive x) (.object freshId)).1 _ |>.mp success
      cases bad
  have f : StringDefine.Frame cfg cx mode p written (StringBox.pointer made.valid) := by
    refine ⟨made.valid,made.size,StringGet.invoked cfg cx made.valid,StringGet.starts cfg cx made.valid,
      rfl,?_,?_⟩
    · intro w
      cases h.symm.trans w
    · intro k y w
      cases h.symm.trans w
      exact ⟨obj,licensed,name,(StringDefine.fresh_iff heap rfl name (StringDefine.clean mode)
        (StringDefine.available licensed)).mpr ⟨missing,rfl⟩⟩
  exact ⟨(Prod.mk.inj (((StringDefine.set_all f h call).1 _).mp success)).2,f⟩

theorem StringDefine.both (cfg : Input) (cx : E .t_execution_ctx)
    (made : StringExotic.Created p.text) (h : p.write = some (word,x))
    (obj : p.construct = true) (licensed : DescriptorScripts.freshField word = true)
    (name : Text.Valid word) (call : Calls BoxedBrand.State) (world : World) :
    Objects.Set call (StringExotic.heap p.text) freshId (.string word)
      (.primitive x) (.object freshId) 3 (.normal true,world) ↔
    world = p.after ∧ ∃ post l,
      StringDefine.Frame cfg cx false p post l ∧ StringDefine.Frame cfg cx true p post l := by
  constructor
  · intro success
    have left := StringDefine.of_set cfg cx false made h obj licensed name call success
    have right := StringDefine.of_set cfg cx true made h obj licensed name call success
    exact ⟨left.1,_,_,left.2,right.2⟩
  · rintro ⟨rfl,post,l,f,_⟩
    exact ((StringDefine.set_all f h call).1 _).mpr rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringDefine.set_all
#print axioms JsProof.JSCert.Source.StringDefine.of_set
#print axioms JsProof.JSCert.Source.StringDefine.both
