import Test262IntlBoundFieldsRead
import ObjectEnumerateFirst
import Test262GeneratorMetaProbe

/-!
Refine the existing capture model by retaining the non-enumerable name
and length. Erasing this metadata restores the exact previous state.
The getter cache continues to return that same enriched object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlBoundFields
open Values Objects


set_option exponentiation.threshold 4096
open Intl.Bound (Service State Data)
open GeneratorMeta (fn key ascii str num trialValue)

def binding (s : Service) : IntlBound.Program := ⟨s,.instance⟩
def arity (s : Service) := (binding s).entry.length
def shape (s : Service) := fn 1 (binding s).entry.name (arity s)
def detailed (s : Service) := (binding s).result.setNode 8 (shape s)
def names := [ascii "length",ascii "name"]

structure Shape (s : Service) : Prop where
  stored : (detailed s).node 8 = some (shape s)
  hidden : (detailed s).setNode 8 IntlBound.method = (binding s).result
  slots : (detailed s).extra.captures 8 = some (s,7)
  returned : IntlBound.Access s (detailed s) (detailed s)
  alias : ∀ call, Get call (detailed s) 2 (key (IntlBound.alias s)) (.object 2) 1
    (.normal (.object 8),detailed s)
  length : (shape s).own (key "length") = some (.data (num (arity s)) false false true)
  name : (shape s).own (key "name") = some (.data (str "") false false true)
  keys : (shape s).ownKeys = names.map Key.string
  ordered : Enumerate.stringsOf true (shape s) = names.map Enumerate.spelling
  callable : IntrinsicType.typeOf (binding s).callable (.object 8) = str "function"

theorem shape_exposed (s : Service) : Shape s := by
  refine ⟨Heap.node_setNode (IntlBound.node (binding s)) _,rfl,rfl,?_,?_,rfl,rfl,rfl,rfl,rfl⟩
  · exact IntlBound.access rfl rfl (Intl.Bound.reused (s:=s) (h:=detailed s) (i:=7) (f:=8) rfl 1)
  · intro call
    let global := (IntlBound.global.put (key (IntlBound.alias s)) (TopLevel.varProperty .undef)).put
      (key (IntlBound.alias s)) (TopLevel.varProperty (.object 8))
    exact ⟨_,.own (o:=global) rfl (Object.own_put ..),.data⟩

def Probe (s : Service) (k : String) (old trial : Objects.Value) :=
  trialValue old = some trial ∧ old ≠ trial ∧
    ∀ call, ∃ h, Properties.Probed call (detailed s) 8 (key k) old trial false h

theorem length_probe (s : Service) :
    Probe s "length" (num (arity s)) (num (arity s - 1)) := by
  have m := shape_exposed s
  have d : num (arity s) ≠ num (arity s - 1) := by cases s <;> decide
  refine ⟨?_,d,fun call => Properties.probed call m.stored m.length d⟩
  cases s <;> kernel_rfl

theorem name_probe (s : Service) :
    Probe s "name" (str "") (str "unlikelyValue") := by
  have m := shape_exposed s
  have d : str "" ≠ str "unlikelyValue" := by decide
  exact ⟨rfl,d,fun call => Properties.probed call m.stored m.name d⟩

def Listed (s : Service) (ks : List Text) :=
  ∀ (factory : Arrays.Factory Data) call box, ∃ out id,
    Enumerate.Enumerates (Enumerate.ordinary factory call box) (detailed s) .names (.object 8) out ∧
    out.result = .normal id ∧
    Enumerate.Created factory (detailed s) (ks.map Enumerate.spelling) id out.heap

theorem listed (s : Service) : Listed s names := by
  intro factory call box
  have m := shape_exposed s
  have small : (Enumerate.stringsOf true (shape s)).length ≤ Arrays.maxLength := by
    rw [m.ordered];decide
  obtain ⟨out,id,ran,normal,created⟩ := Enumerate.names_created m.stored small factory call box
  rw [m.ordered] at created
  exact ⟨out,id,ran,normal,created⟩

end JsProof.Test262.IntlBoundFields
