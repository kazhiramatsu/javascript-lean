import JSourceReadConstruct

/-! Bind one fresh object and carry its post-assignment state to the
    assertion list. The fixture supplies permission through ordinary Set.
    The typed side checks absence before its primitive store. -/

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
variable {p : Setup} {a : Assertion} {x : Datum} {program : Program} {helpers : Bool}

def StringGet.ValidWrite (p : Setup) : Prop :=
  ∀ k x, p.write = some (k,x) → Text.Valid k

def StringGet.Starts (cfg : Input) (cx : E .t_execution_ctx)
    (p : Setup) (valid : Text.Valid p.text) : Prop :=
  Typed.Derives cfg (StringGet.start p valid cx) ∧
  Execution.Derives cfg (StringGet.start p valid cx)

def StringGet.Updated (cfg : Input) (cx : E .t_execution_ctx) (valid : Text.Valid str)
    (st : E .t_state) (k : Text) (x : Datum) : Prop :=
  ∃ key : Text.Valid k,
    (∃ prior, StringOwn.Derives cfg (StringBox.final valid) cx (StringBox.pointer valid)
        (HeapReplay.key key) prior ∧
      prior.val = answer (StringBox.final valid).val (readDescriptor none)) ∧
    ∀ post, holds (F.object_set_property_5 (StringBox.final valid) (StringBox.pointer valid)
      (HeapReplay.key key) (HeapReplay.attribute (.fresh (.primitive x))) post) ↔ post = st

structure StringGet.Frame (cfg : Input) (cx : E .t_execution_ctx) (p : Setup)
    (st : E .t_state) (l : E .t_object_loc) : Prop where
  made : StringExotic.Created p.text
  stored : p.Stored
  started : StringGet.Starts cfg cx p made.valid
  pointer : l = StringBox.pointer made.valid
  unchanged : p.write = none → st = StringBox.final made.valid
  changed : ∀ k x, p.write = some (k,x) → StringGet.Updated cfg cx made.valid st k x
  heap : StringGet.Heap st l (StringGet.table p) p.text

theorem StringGet.Frame.valid (f : StringGet.Frame cfg cx p st l) : StringGet.ValidWrite p := by
  intro k x w
  obtain ⟨valid,_⟩ := f.changed k x w
  exact valid

theorem StringGet.after_write (made : StringExotic.Created p.text) (stored : p.Stored)
    (w : p.write = some (word,x)) (valid : Text.Valid word) :
    let first := StringGet.allocate made.valid made.size
    let desc := Descriptor.fresh (.primitive x)
    let post := first.layout.ready.put valid desc
    StringGet.Updated cfg cx made.valid post word x ∧
      StringGet.Heap post (StringBox.pointer made.valid) (StringGet.table p) p.text := by
  intro first desc post
  rw [Setup.Stored,w] at stored
  obtain ⟨_,fresh,success,_⟩ := stored
  have missing := (StringGet.absence made fresh success).1
  rw [made.exotic] at missing
  constructor
  · exact ⟨valid,(StringOwn.total first.layout valid cfg cx none).mpr missing,
      first.layout.ready.set_iff valid desc⟩
  · rw [StringGet.table,w]
    exact first.put valid x true true true

theorem StringGet.frame_iff (cfg : Input) (cx : E .t_execution_ctx) :
    (∃ st l, StringGet.Frame cfg cx p st l) ↔ p.ready = true ∧ StringGet.ValidWrite p := by
  constructor
  · rintro ⟨st,l,frame⟩
    exact ⟨StringGet.ready_iff.mpr ⟨frame.made,frame.stored⟩,frame.valid⟩
  rintro ⟨ok,safe⟩
  obtain ⟨made,stored⟩ := StringExotic.stored ok
  have start := StringGet.starts (p := p) cfg cx made.valid
  cases w : p.write with
  | none =>
    refine ⟨_,_,made,stored,start,rfl,fun _ => rfl,?_,?_⟩
    · intro k x eq
      rw [w] at eq
      cases eq
    · rw [StringGet.table,w]
      exact StringGet.allocate made.valid made.size
  | some pair =>
    obtain ⟨k,x⟩ := pair
    have changed := StringGet.after_write (cfg := cfg) (cx := cx) made stored w (safe k x w)
    refine ⟨_,_,made,stored,start,rfl,?_,?_,changed.2⟩
    · intro eq
      rw [w] at eq
      cases eq
    · intro k' x' eq
      rw [w] at eq
      cases eq
      exact changed.1

theorem StringGet.Frame.unique {s : E .t_state} {a : E .t_object_loc}
    (left : StringGet.Frame cfg cx p st l) (right : StringGet.Frame cfg cx p s a) :
    st = s ∧ l = a :=
  ⟨Subtype.ext (left.heap.contents.trans right.heap.contents.symm),
    left.pointer.trans right.pointer.symm⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringGet.Frame.valid
#print axioms JsProof.JSCert.Source.StringGet.after_write
#print axioms JsProof.JSCert.Source.StringGet.frame_iff
#print axioms JsProof.JSCert.Source.StringGet.Frame.unique
