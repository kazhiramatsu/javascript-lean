import JSourceReadRun

/-! Compare both concrete prototype chains and the same ordinary
    modification. The typed wrapper installs length as an actual
    descriptor. The Test262 receiver materializes the indexed entries. -/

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

def StringGet.withWrite (base : Object) (write : Option (Text × Datum)) :=
  match write with
  | none => base
  | some (k,x) => base.put (.string k) (.fresh (.primitive x))

def StringGet.table (p : Setup) :=
  StringGet.withWrite (StringIndex.base (some 70) p.text) p.write

def StringGet.node (p : Setup) :=
  StringGet.withWrite (Receiver.string p.text).node p.write

theorem StringGet.table_safe (p : Setup) : StringGet.Safe (StringGet.table p) := by
  rw [StringGet.table]
  cases p.write with
  | none => exact StringGet.base _
  | some pair =>
    obtain ⟨_,_⟩ := pair
    exact (StringGet.base _).put _ _ true true true

theorem StringGet.location (made : StringExotic.Created p.text) :
    p.after.node freshId = some (StringGet.node p) := by
  rw [Setup.after,StringGet.node]
  cases p.write with
  | none => exact made.lookup
  | some pair => cases pair; exact Heap.node_setNode made.lookup _

theorem StringGet.modern (made : StringExotic.Created p.text) (k : Objects.Key) :
    (StringGet.node p).own k = StringIndex.own p.text (StringGet.table p) k := by
  rw [StringGet.node,StringGet.table]
  cases p.write with
  | none => exact made.exotic k
  | some pair =>
    obtain ⟨word,x⟩ := pair
    simp only [StringGet.withWrite]
    by_cases eq : k = .string word
    · subst k
      rw [StringIndex.own,Object.own_put,Object.own_put]
    rw [Object.own_put_other _ eq,made.exotic,StringIndex.own,StringIndex.own,
      Object.own_put_other _ eq]
    rfl

theorem StringGet.parent_kept {i : Nat} {obj : Object} (p : Setup) (ne : i ≠ freshId)
    (lookup : BoxedBrand.initial.node i = some obj) : p.after.node i = some obj := by
  have base : (StringExotic.heap p.text).node i = some obj :=
    BoxedBrand.keeps (.string p.text) _ lookup
  rw [Setup.after]
  cases p.write with
  | none => exact base
  | some pair =>
    cases pair
    exact (Heap.node_setNode_other _ ne _).trans base

theorem StringGet.parent_absent (licensed : StringExotic.available word = true)
    (p : Setup) : search p.after Family.string.proto (.string word) 2 = some none := by
  have one := StringGet.parent_kept p (by decide : Family.string.proto ≠ freshId)
    (BoxedBrand.home .string)
  have two := StringGet.parent_kept p (by decide : 0 ≠ freshId)
    (by rfl : BoxedBrand.initial.node 0 = some (BoxedBrand.parent none 6))
  have gone := StringGet.absent (o:=BoxedBrand.familyNode .string) licensed (by decide +kernel)
  have endKey := StringGet.absent (o:=BoxedBrand.parent none 6) licensed (by decide +kernel)
  exact Search.run (.parent one gone (by rfl : (BoxedBrand.familyNode .string).prototype =
    some 0) (.missing two endKey rfl))

theorem StringGet.root (p : Setup) : (StringGet.node p).prototype = some Family.string.proto := by
  rw [StringGet.node]
  cases p.write with
  | none => rfl
  | some pair => cases pair; rfl

theorem StringGet.search (made : StringExotic.Created p.text)
    (licensed : StringIndex.own p.text (StringGet.table p) (.string word) = none →
      StringExotic.available word = true) :
    Objects.search p.after freshId (.string word) 3 =
      some ((StringIndex.own p.text (StringGet.table p) (.string word)).map
        (fun d => ⟨freshId,d⟩)) := by
  cases seen : StringIndex.own p.text (StringGet.table p) (.string word) with
  | some desc =>
    exact Search.run (.own (StringGet.location made) ((StringGet.modern made _).trans seen))
  | none =>
    exact Search.run (.parent (StringGet.location made) ((StringGet.modern made _).trans seen)
      (StringGet.root _) (search_iff.mpr (StringGet.parent_absent (licensed seen) p)))

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringGet.table_safe
#print axioms JsProof.JSCert.Source.StringGet.location
#print axioms JsProof.JSCert.Source.StringGet.modern
#print axioms JsProof.JSCert.Source.StringGet.parent_kept
#print axioms JsProof.JSCert.Source.StringGet.parent_absent
#print axioms JsProof.JSCert.Source.StringGet.root
#print axioms JsProof.JSCert.Source.StringGet.search
