import Test262AssignmentReadonlyRead

/-!
Only the selected intrinsic's own property is reachable. For the
inherited path, construct the empty function, evaluate the descriptor
object, perform ToPropertyDescriptor and DefineOwnProperty, and use
the constructor's actual prototype when allocating the instance.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentReadonly
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open CompoundAccess (constant require_eq)
open JsProof.Test262.Runtime (Lexeme)

structure Frame where
  start : World
  receiver : ObjectId
  owner : ObjectId
  name : Text
  value : V
  configurable : Bool

def Frame.property (p : Frame) := Key.string p.name
def Frame.descriptor (p : Frame) := Descriptor.data p.value false false p.configurable

def own (name : String) (value : V) (function := false) (configurable := false) : Frame :=
  let base : Object := if function then ObjectBox.functionObject 1 else
    {prototype := some ObjectBox.Brand.ordinary.prototype}
  let obj := base.put (key name) (.data value false false configurable)
  let (id,t) := ObjectBox.initial.allocate obj
  ⟨t,id,id,GeneratorMeta.ascii name,value,configurable⟩

def install (old : V) : Option Frame := do
  let (.object ctor,h) := ObjectBox.generated ObjectBox.initial .undef | none
  let .object proto ← ObjectBox.read h ctor (key "prototype") | none
  let (fields,t) := ObjectBox.literalObject h [(key "value",old)]
  let (.normal value,u) ← Objects.Properties.defineProperty .object
    CompoundWrite.descriptorHooks t t.nodes.length (.object proto) (key "bar") fields | none
  guard (decide (value = .object proto))
  let .object actual ← ObjectBox.read u ctor (key "prototype") | none
  guard (decide (actual = proto))
  let (id,w) := u.allocate {prototype := some actual}
  return ⟨w,id,proto,GeneratorMeta.ascii "bar",old,false⟩

def Site.frame : Site → Option Frame
  | .maxValue => some (own "MAX_VALUE" (.primitive (.number (.ofBits 0x7fefffffffffffff))) true)
  | .pi => some (own "PI" (.primitive (.number Constants.Positive.pi.value)))
  | .e => some (own "E" (.primitive (.number Constants.Positive.e.value)))
  | .infinity => some (own "Infinity" (.primitive (.number .posInfinity)))
  | .undefined => some (own "undefined" .undef)
  | .arity => some (own "length" (num 1) true true)
  | .inherited old => install old

def Frame.locked (p : Frame) : Bool :=
  match search p.start p.receiver p.property p.start.nodes.length with
  | some (some hit) => decide (hit.owner = p.owner) && decide (hit.descriptor = p.descriptor)
  | _ => false

def Frame.Locked (p : Frame) : Prop :=
  Search p.start p.receiver p.property p.start.nodes.length (some ⟨p.owner,p.descriptor⟩)

theorem locked_iff {f : Frame} : f.locked = true ↔ f.Locked := by
  rw [Frame.locked,Frame.Locked,search_iff]
  cases search f.start f.receiver f.property f.start.nodes.length with
  | none => constructor <;> intro bad <;> cases bad
  | some hit =>
    cases hit with
    | none => constructor <;> intro bad <;> cases bad
    | some found =>
      obtain ⟨owner,desc⟩ := found
      constructor
      · intro ok
        rw [Bool.and_eq_true] at ok
        have a : owner = f.owner := of_decide_eq_true ok.1
        have b : desc = f.descriptor := of_decide_eq_true ok.2
        rw [a,b]
      · intro ok
        cases ok
        rw [Bool.and_eq_true]
        exact ⟨decide_eq_true rfl,decide_eq_true rfl⟩
end JsProof.Test262.AssignmentReadonly
