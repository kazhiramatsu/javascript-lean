import Test262TypedFromTruncateRead
import Test262TypedFromEditResult
import Test262TypedStaticEditConvert
import Test262TypedStaticEditInspect
import Test262ArraySizeRealm

/-!
Capture the three original items via the native Array iterator. An
ordinary numeric callback can access the source by closure even after
the iterator's exhaustion. Use ArraySetLength on this very object.
The .edited event here reports the source's new element count.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedFromTruncate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays.Static (Context Runs run End Ops)
open TypedArrays.Species (number)
open Assign (indexKey lengthKey)
open TypedStaticGate (ordinary)
open TypedStaticGate.Id (typed fromFn src arrayProto)
open TypedFromEdit (Memory State Config Event emit unsupported)

open TypedFromEdit (concreteParent)
open Arrays.SetLength (Sets)
open TypedStaticEdit (fresh)
def box := concreteParent + 1
def fn := box+1
def q : Config := ⟨.array,[],none,none⟩

def list (p : Program) := [number p.left,Objects.Value.object box,number p.right]
def input (p : Program) := Arrays.build (some arrayProto) 3 ((list p).map some)
def concrete := TypedStaticGate.concrete.put ConstructorRealm.protoKey
  (.data (.object concreteParent) false false false)

def initial (p : Program) : Memory :=
  let h := TypedFromEdit.initial q (fresh 0 0) (fresh 0 0)
  let value := ordinary.put Conversion.valueOfKey (.fresh (.object fn))
  let t := (h.nodes.set src (input p)).set typed concrete
  {h with nodes:=t ++ [value,ordinary]}

def Lookup (p : Program) :=
  let h := initial p
  Arrays.literal (some arrayProto) ((list p).map some) = some (input p) ∧
  h.node src = some (input p) ∧
  ∀ call : Calls State,
    Get call h typed (key "from") (.object typed) h.nodes.length (.normal (.object fromFn),h) ∧
    Get call h box Conversion.valueOfKey (.object box) h.nodes.length (.normal (.object fn),h)

theorem lookup (p : Program) : Lookup p :=
  ⟨rfl,rfl,fun _ => ⟨get_iff.mpr rfl,get_iff.mpr rfl⟩⟩

def setter := ArraySize.methods (S:=State) TypedStaticGate.Id.errorProto

def cut (p : Program) (h : Memory) : Option (Outcome State V) := do
  let (.normal true,t) ← Arrays.SetLength.set setter src (number p.truncate) h | none
  guard (decide (t.nodes.length = h.nodes.length))
  return (.normal (number p.middle),emit t (.edited (some p.truncate)))

def call (p : Program) : Calls State := fun f self args h =>
  if f = fn ∧ self = .object box ∧ args = [] then (cut p h).getD (unsupported h)
  else unsupported h

def methods (p : Program) : TypedStaticEdit.Methods where
  get h i k := get (call p) h i k (.object i) h.nodes.length
  callable _ v := decide (v = .object fn)
  call h f self args := match f with
    | .object id => some (call p id self args h)
    | _ => none

theorem assigned {p : Program} {h g : Memory} {r} (ok : cut p h = some (r,g)) :
    ∃ t, Sets setter src (number p.truncate) h (.normal true,t) ∧
      (∀ strict, Arrays.SetLength.Invoked setter src (.assign strict (number p.truncate))
        h (.normal (number p.truncate),t)) ∧
      t.nodes.length = h.nodes.length ∧
      g = emit t (.edited (some p.truncate)) ∧ r = .normal (number p.middle) := by
  obtain ⟨⟨u,t⟩,step,rest⟩ := unpack ok
  cases u with
  | normal x =>
    cases x with
    | false => cases rest
    | true =>
      obtain ⟨_,eq,last⟩ := unpack rest
      cases last
      have set := Arrays.SetLength.set_iff.mp step
      refine ⟨t,set,?_,of_decide_eq_true (guarded eq),rfl,rfl⟩
      intro strict
      refine ⟨_,set,?_⟩
      cases strict <;> rfl
  | _ => cases rest
end JsProof.Test262.TypedFromTruncate
