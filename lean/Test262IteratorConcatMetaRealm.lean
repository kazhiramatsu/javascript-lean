import Test262IteratorConcatMetaRead
import Test262IteratorCounterMethods
import ObjectTag

/-!
ECMA-262 2026 §17 excludes the rest parameter from function length.
Resolve the static method in the ordinary initial realm, the two own
function properties and the shared helper prototype.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorConcatMeta
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum number)
open IteratorPlan (Method staticRead hidden iterProto iterCtor)
open IteratorTrace (Memory Response Cell data root setLocal localValue stuck)
open Iteration (Record)
open Iteration.Helper (Request)
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey valueKey doneKey)
open IteratorStream (completed complete_ok Source iteratorKey)
open IteratorFrom (func cfg)
open IteratorBox.Driver (Actions)
open IteratorTrace (save sequence result)
open IteratorInner (extend mapActions)
open IteratorTrace (bump)
open IteratorBox.Driver (core byRequest property)
open Iteration.Helper (phase)
open IteratorTrace (helperProto)
open IteratorPlan (Binding)
open IteratorFrom (ObjectResult)
open IteratorTrace (reserve)
open IteratorConcat (Session installed begin ask)
open IteratorInner.ValuesPath (atNat beginAt actions)
open IteratorTrace (arrayProto arrayObject valuesFn)
open GeneratorMeta (Probe ascii)
open IteratorConcat (concatId methodKey)
open IteratorShape (functionProto)

def entry : JsProof.Test262.Properties.Method := ⟨["Iterator"],"concat","concat",0⟩

def initial : Memory :=
  let h := IteratorConcat.initial.setNode concatId (GeneratorMeta.fn functionProto "concat" 0)
  h.setNode arrayProto (arrayObject.put (key "values") (hidden valuesFn))

theorem method :
    (∀ call, Get call initial iterCtor methodKey (.object iterCtor) initial.nodes.length
      (.normal (.object concatId),initial)) ∧
    initial.node concatId = some (GeneratorMeta.fn functionProto "concat" 0) ∧
    Lineage.direct initial concatId = some (.normal (.object functionProto),initial) ∧
    ¬ Constructors.Constructible (.method entry) :=
  ⟨IteratorPlan.static_get rfl,rfl,rfl,Constructors.method_not_constructor _⟩

def inspected : Option Text → ObjectId × Key
  | none => (iterCtor,methodKey)
  | some name => (concatId,.string name)

def metadata (field : Option Text) (q : Probe) : Option Memory := do
  guard (installed initial)
  let (target,k) := inspected field
  IteratorProps.verify initial target k q
  return initial

theorem probed {field q z} (ok : metadata field q = some z) :
    z = initial ∧ installed initial = true ∧
      ∃ d after, GeneratorMeta.Probed (IteratorProps.graph initial) (inspected field).1
        (inspected field).2 q d after := by
  obtain ⟨_,yes,rest⟩ := unpack ok
  obtain ⟨⟨⟩,read,eq⟩ := unpack rest
  cases eq
  exact ⟨rfl,guarded yes,IteratorProps.verified read⟩

def prototype : Option Memory := do
  guard (installed initial)
  let p ← IteratorProps.parentOf initial concatId
  guard (p == functionProto)
  return initial

def constructor : Option Memory := do
  guard (installed initial)
  guard (!Constructors.isConstructor (.method entry))
  return initial

def typeOf (d : Datum) : Option Memory := do
  guard (installed initial)
  let _ ← initial.node concatId
  guard (decide (d = .text (ascii "function")))
  return initial

theorem function_type {d z} (ok : typeOf d = some z) :
    d = .text (ascii "function") ∧ z = initial ∧
    (∀ call, Get call initial iterCtor methodKey (.object iterCtor) initial.nodes.length
      (.normal (.object concatId),initial)) ∧
    ¬ Constructors.Constructible (.method entry) := by
  obtain ⟨_,_,rest⟩ := unpack ok
  obtain ⟨_,_,rest⟩ := unpack rest
  obtain ⟨_,yes,eq⟩ := unpack rest
  exact ⟨of_decide_eq_true (guarded yes),(Option.some.inj eq).symm,method.1,method.2.2.2⟩

def tagOps : Tagging.Operations Cell where
  realm := ⟨root,fun _ => none,fun s _ _ => s⟩
  brands := ⟨fun h i => (h.node i).any (fun o => o.prototype == some arrayProto),
    fun _ _ => .ordinary⟩
  slots := fun _ _ => {}
  get h i k self := get (core actions).call h i k self h.nodes.length

def linked (h : Memory) (i p : ObjectId) (q : Request) : Bool :=
  decide (staticRead h i (property q) = some (.object (byRequest q))) &&
    decide (staticRead h p (property q) = some (.object (byRequest q)))

def inspect (h : Memory) (p : ObjectId) (s : Session) (tag : Datum) : Option Memory := do
  let base ← IteratorProps.parentOf h s.id
  guard (decide (base = p))
  guard (linked h s.id p .next && linked h s.id p .leave)
  let (.normal value,t) ← Tagging.run tagOps h (.object s.id) | none
  guard (!(data t).invalid)
  guard (decide (value = .primitive tag))
  return t

theorem inspected_helper {h p s tag z} (ok : inspect h p s tag = some z) :
    Lineage.direct h s.id = some (.normal (.object p),h) ∧
      linked h s.id p .next = true ∧ linked h s.id p .leave = true ∧
      Tagging.Describes tagOps h (.object s.id) (.normal (.primitive tag),z) := by
  obtain ⟨base,proto,rest⟩ := unpack ok
  obtain ⟨_,eq,rest⟩ := unpack rest
  obtain ⟨_,both,rest⟩ := unpack rest
  obtain ⟨⟨exit,t⟩,ran,rest⟩ := unpack rest
  cases exit with
  | normal v =>
    obtain ⟨_,_,rest⟩ := unpack rest
    obtain ⟨_,same,eq2⟩ := unpack rest
    cases eq2
    have value : v = .primitive tag := of_decide_eq_true (guarded same)
    have parent : base = p := of_decide_eq_true (guarded eq)
    cases value
    cases parent
    exact ⟨IteratorProps.parent_of proto,(Bool.and_eq_true_iff.mp (guarded both)).1,
      (Bool.and_eq_true_iff.mp (guarded both)).2,Tagging.sound ran⟩
  | _ => cases rest
end JsProof.Test262.IteratorConcatMeta
