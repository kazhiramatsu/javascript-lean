import Test262CompoundWriteRead
import ObjectDefineProperty
import ObjectIntegrityOrdinary

/-!
Construct the empty object, descriptor and optional getter as ordinary
objects. Convert the descriptor before defining it on the target.
Object.preventExtensions changes the extensibility bit. The installed
getter is called with that target as receiver and no arguments.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundWrite
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open Objects.Compound (Operator)
open Objects.Compound.Property (Hooks Expression)

def target : ObjectId := ObjectBox.initial.nodes.length
def obj : V := .object target

def base : World := (ObjectBox.literalObject ObjectBox.initial []).2

def call : Calls State := fun i receiver args h =>
  if args.isEmpty && decide (receiver = obj) then
    match ObjectBox.functionResult h i with
    | some v => (.normal v,h)
    | none => (.throwValue .undef,h)
  else (.throwValue .undef,h)

def descriptorHooks : Objects.Properties.Hooks State := ⟨call,ObjectBox.callable⟩

def hooks : Hooks State where
  realm := ObjectBox.realm
  calls := call
  toKey _ _ := none

def attributes (getter : Bool) (v : V) : V × World :=
  let (head,h) := if getter then
      let (fn,t) := ObjectBox.generated base v
      ([(key "get",fn),(key "set",Value.undef)],t)
    else ([(key "value",v),(key "writable",flag false)],base)
  ObjectBox.literalObject h (head ++ [(key "enumerable",flag true),(key "configurable",flag true)])

def define (getter : Bool) (v : V) : Option World := do
  let (source,t) := attributes getter v
  let (.normal (.object i),h) ← Objects.Properties.defineProperty .object descriptorHooks t
    t.nodes.length obj (key "prop") source | none
  guard (decide (i = target))
  return h

def Setup.prepare : Setup → Option World
  | .closed => do
    let (.normal true,h) ← Integrity.ordinary.prevent base target | none
    return h
  | .readonly v => define false v
  | .getter v => define true v

theorem definition {getter : Bool} {v : V} {h : World} (ok : define getter v = some h) :
    ∃ source t fields u before after,
      attributes getter v = (source,t) ∧
      Objects.Properties.toDescriptor descriptorHooks t t.nodes.length source =
        some (.normal fields,u) ∧ fields.valid = true ∧
      u.node target = some before ∧ Objects.Properties.Applied before (key "prop") fields after ∧
      h.node target = some after ∧ h = u.setNode target after := by
  rw [define] at ok
  obtain ⟨⟨out,t⟩,step,rest⟩ := unpack ok
  cases out with
  | typeError | throwValue => cases rest
  | normal result =>
    cases result with
    | primitive | symbol => cases rest
    | object i =>
      obtain ⟨_,check,done⟩ := unpack rest
      cases done
      have eq := of_decide_eq_true (guarded check)
      rw [eq] at step
      obtain ⟨_,_,_,_,conversion,valid,node,apply,update,finish⟩ :=
        Objects.Properties.successful_definition step
      exact ⟨_,_,_,_,_,_,rfl,conversion,valid,node,apply,update,finish⟩

theorem closed {h : World} (ok : Setup.closed.prepare = some h) :
    ∃ o, h.node target = some o ∧ o.extensible = false := by
  cases ok
  exact ⟨_,rfl,rfl⟩

theorem getter_call {i : ObjectId} {v : V} {h : World} (ok : ObjectBox.functionResult h i = some v) :
    call i obj [] h = (.normal v,h) := by
  rw [call,ok]; rfl
end JsProof.Test262.CompoundWrite
