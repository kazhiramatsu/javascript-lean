import JSourceReplayCarry

/-! Bind the one optional assignment and its exact descriptor in both
machines. The original Test262 Set and new object creation are retained.
The fields of Frame do not merely assert that a post-state exists. -/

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
variable {p : Setup} {s : E .t_state} {l : E .t_object_loc} {o : Object}
  {name : Text} {v : Datum} {a : Assertion} {d : Option Descriptor}

def StringReplay.ordinary (p : Setup) : Object :=
  match p.write with
  | none => {}
  | some (k,x) => ({} : Object).put (.string k) (.fresh (.primitive x))

def StringReplay.setupGate (p : Setup) : Bool :=
  match p.write with
  | none => true
  | some (k,_) =>
    StringReplay.covered k && decide (StringIndex.property p.text (.string k) = none)

structure StringReplay.Frame (p : Setup) (s : E .t_state) (l : E .t_object_loc) : Prop where
  created : Created p.text
  assigned : p.Stored
  allocated : (F.object_alloc_2 F.state_initial_0
    (ByteIndex.boxed p.text created.valid)).val =
    pair l.val (ByteIndex.state p.text created.valid).val
  ready : HeapReplay.Ready s l (StringReplay.ordinary p) sampleClass.val
    (StringReplay.methods p.text)
  initial : p.write = none → s = ByteIndex.state p.text created.valid
  changed : ∀ k x, p.write = some (k,x) →
    let pre := ByteIndex.state p.text created.valid
    let entry := Descriptor.fresh (.primitive x)
    StringReplay.LookupAt pre l k none ∧
    StringReplay.Definition pre l k (.primitive x) s ∧
    ∃ valid : Text.Valid k, ∀ t,
      holds (F.object_set_property_5 pre l (HeapReplay.key valid) (HeapReplay.attribute entry) t) ↔
      t = s

theorem StringReplay.frame (made : Created p.text) (set : p.Stored)
    (good : StringReplay.setupGate p = true) :
    ∃ s l, StringReplay.Frame p s l := by
  let st := ByteIndex.state p.text made.valid
  let obj := ByteIndex.location p.text made.valid
  cases w : p.write with
  | none =>
    refine ⟨st,obj,made,set,ByteIndex.allocated _ _,?_,fun _ => rfl,?_⟩
    · rw [StringReplay.ordinary,w]
      exact StringReplay.ready p.text made.valid
    · intro k x key
      rw [w] at key
      contradiction
  | some pair =>
    obtain ⟨k,x⟩ := pair
    simp only [StringReplay.setupGate,w,Bool.and_eq_true,decide_eq_true_iff] at good
    have valid := StringReplay.word good.1
    have miss := StringReplay.fresh made.valid good.1 good.2
    let desc := Descriptor.fresh (.primitive x)
    let post := StringReplay.written made.valid valid desc
    let start := StringReplay.ready p.text made.valid
    refine ⟨post,obj,made,set,ByteIndex.allocated _ _,?_,?_,?_⟩
    · rw [StringReplay.ordinary,w]
      exact start.afterPut valid desc
    · intro h
      rw [w] at h
      contradiction
    · intro other y eq
      rw [w] at eq
      cases eq
      exact ⟨miss.paired,StringReplay.define made.valid valid miss _,
        valid,fun t => start.set_iff valid desc t⟩

theorem StringReplay.Frame.elsewhere (f : StringReplay.Frame p s l)
    (sep : StringReplay.Separate p name) (ok : StringReplay.covered name = true)
    (seen : StringReplay.Seen p a name v d) : StringReplay.LookupAt s l name d := by
  apply StringReplay.carry f.created.valid f.ready ok _ (StringReplay.primal f.created sep ok seen)
  rw [StringReplay.ordinary]
  cases w : p.write with
  | none => rfl
  | some pair =>
    obtain ⟨k,x⟩ := pair
    have ne : Key.string name ≠ .string k := fun eq => sep _ _ w (Key.string.inj eq)
    exact (Object.own_put_other _ ne _).trans rfl

theorem StringReplay.Frame.here (f : StringReplay.Frame p s l)
    (wrote : p.write = some (name,v)) :
    StringReplay.LookupAt s l name (some (.fresh (.primitive v))) := by
  obtain ⟨_,_,valid,_⟩ := f.changed _ _ wrote
  apply f.ready.string_read rfl valid
  rw [StringReplay.ordinary,wrote]
  exact Object.own_put _ _ _

theorem StringReplay.read_own_value (set : p.Stored) (wrote : p.write = some (name,v)) {x : Datum}
    (got : ByteIndex.ReadAt p name x) :
    v = x ∧ ∃ o, p.after.node freshId = some o ∧
      o.own (.string name) = some (Descriptor.fresh (.primitive x)) := by
  rw [Setup.Stored,wrote] at set
  obtain ⟨o,live,desc⟩ := set.2.2.2
  let call : Calls JsProof.Test262.BoxedBrand.State := fun _ _ _ h => (.typeError,h)
  have one : Get call p.after freshId (.string name) (receiver p.text p.construct) 1
      (.normal (.primitive v),p.after) := ⟨_,.own live desc,.data⟩
  have eq := Get.deterministic one (got call)
  have value := Objects.Value.primitive.inj (Objects.Completion.normal.inj (congrArg Prod.fst eq))
  exact ⟨value,o,live,value ▸ desc⟩


end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringReplay.frame
#print axioms JsProof.JSCert.Source.StringReplay.Frame.elsewhere
#print axioms JsProof.JSCert.Source.StringReplay.Frame.here
#print axioms JsProof.JSCert.Source.StringReplay.read_own_value
