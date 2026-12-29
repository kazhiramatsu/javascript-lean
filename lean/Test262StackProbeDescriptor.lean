import Test262StackProbeMemory
import Test262PropertyHelper

/-!
The propertyHelper.js accessor path passes an empty descriptor for each function's descriptor-object slot. Name and length are probed for value, writability and visibility. The configurable expectation is undefined there, so only the final prototype slot is deleted. The helper has no restore flag.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackProbe
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorIdentity (Target place isError Branded)
open ErrorFamily (Family)
open StackAccess (Store V Realm Role key home getter setter start unused callbacks getStack)

def bag (g s : ObjectId) (e c : Bool) : Object :=
  { prototype := some 0
    properties := [
      (varKey "get",.fresh (.object g)),(varKey "set",.fresh (.object s)),
      (varKey "enumerable",.fresh (.primitive (.flag e))),
      (varKey "configurable",.fresh (.primitive (.flag c)))] }

def current := bag getter setter false true
def desc (h : Store) := (place h false current).2

theorem projected (ready : Frame h) :
    Realm.local_.prototype.own key = some (.accessor (some getter) (some setter) false true) ∧
    h.node home = some Realm.local_.prototype ∧
    (desc h).node h.nodes.length = some current ∧
    current.own (varKey "value") = none ∧ current.own (varKey "writable") = none ∧
    ∀ r : Role, Get unused (desc h) h.nodes.length (varKey r.word) (.object h.nodes.length) 1
      (.normal (.object (Realm.local_.fn r)),desc h) := by
  have n : (desc h).node h.nodes.length = some current :=
    ErrorIdentity.place_node _ false _
  refine ⟨ready.original.own,ready.original.home,n,rfl,rfl,?_⟩
  intro r;cases r <;> exact ⟨_,.own n rfl,.data⟩

def Inspect (h : Store) (i : ObjectId) (field : String) (old trial : V) :=
  let k := varKey field
  ∃ o, h.node i = some o ∧ o.own k = some (.data old false false true) ∧
    Get unused h i k (.object i) 1 (.normal old,h) ∧
    ¬ Properties.Enumerates h i k ∧ Properties.WriteProbe unused h i k old trial false h

theorem readonly {h : Store} (node : h.node i = some o)
    (found : o.own (varKey field) = some (.data old false false true)) (diff : old ≠ trial) :
    Inspect h i field old trial :=
  ⟨o,node,found,⟨_,.own node found,.data⟩,Properties.hidden node found,
    h,old,⟨_,.own node found,.readonly⟩,⟨_,.own node found,.data⟩,
    Bool.eq_false_iff.mpr (fun yes => diff ((Properties.same_iff ..).mp yes)),.inr ⟨rfl,rfl⟩⟩

def numberValue (n : Nat) : V := .primitive (.number (.ofNat n))
def alternate : Role → V
  | .get => numberValue 1
  | .set => numberValue 0

def FunctionChecks (h : Store) (i : ObjectId) (r : Role) :=
  let f := Realm.local_.fn r
  Get unused h i (varKey r.word) (.object i) 1 (.normal (.object f),h) ∧
    GeneratorMeta.Role.builtIn.callable = true ∧
    Inspect h f "name" (text (ascii r.label)) (text (ascii "unlikelyValue")) ∧
    Inspect h f "length" (numberValue r.length) (alternate r)

theorem function_checks (ready : Frame h) (r : Role) :
    FunctionChecks (desc h) h.nodes.length r := by
  obtain ⟨node,name,len,_⟩ := StackAccess.label .local_ r
  have fn : (desc h).node (Realm.local_.fn r) = some (Realm.local_.body r) :=
    ErrorIdentity.place_preserves _ _ (ready.keeps _ _ node)
  refine ⟨(projected ready).2.2.2.2.2 r,rfl,readonly fn name ?_,readonly fn len ?_⟩
  · cases r <;> decide
  · cases r <;> decide

def deleted (h : Store) := (desc h).setNode home (Realm.local_.prototype.erase key)

structure Helper (h t : Store) : Prop where
  snapshot : h.node home = some Realm.local_.prototype ∧ Realm.local_.prototype.own key =
    some (.accessor (some getter) (some setter) false true)
  bag : (desc h).node h.nodes.length = some current
  getter : FunctionChecks (desc h) h.nodes.length .get
  setter : FunctionChecks (desc h) h.nodes.length .set
  hidden : ¬ Properties.Enumerates (desc h) home key
  delete : Properties.delete (desc h) home key = some (.normal true,t)
  absent : ∃ o, t.node home = some o ∧ o.own key = none

theorem helper (ready : Frame h) : Helper h (deleted h) := by
  have n := ready.original.home
  have slot := ready.original.own
  have after : (desc h).node home = some Realm.local_.prototype :=
    ErrorIdentity.place_preserves false current n
  have del := Properties.delete_present after slot rfl
  refine ⟨⟨n,slot⟩,(projected ready).2.2.1,function_checks ready _,function_checks ready _,
    ?_,del.1,_,del.2⟩
  intro seen
  cases seen with
  | own other prop vis =>
    cases Option.some.inj (after.symm.trans other)
    cases Option.some.inj (slot.symm.trans prop)
    cases vis
  | parent other miss =>
    cases Option.some.inj (after.symm.trans other)
    rw [miss] at slot
    cases slot

end JsProof.Test262.StackProbe
