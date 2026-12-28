import ObjectKeyedInsertLaws
import Test262KeyedShape
import Test262KeyedScan

/-!
Additional built-ins from ECMA-262 2026 §§24.1.3.7–8, 24.3.3.4–5.
Only the Map and WeakMap prototypes gain these methods. This Realm
is separate from the 2025 profiles. Function objects and their name
and length properties are ordinary data descriptors in the graph.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedInsert
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.Insert (Owner)
open KeyedTable (Brand Leaf Base State)
open ObjectBox (World)

abbrev Tokens := KeyedTable.Tokens
def lexAll := KeyedScan.lexAll

structure Site where
  owner : Owner
  op : Keyed.Insert.Op
  deriving Repr, Lean.ToExpr, DecidableEq

def Site.proto (site : Site) := KeyedTable.proto site.owner.kind

def first := KeyedTable.realm.nodes.length

def Site.id : Site → ObjectId
  | ⟨.map,.direct⟩ => first
  | ⟨.map,.computed⟩ => first+1
  | ⟨.weakMap,.direct⟩ => first+2
  | ⟨.weakMap,.computed⟩ => first+3

def Site.property (site : Site) := key site.op.label

def Site.method (site : Site) : JsProof.Test262.Properties.Method :=
  ⟨[site.owner.kind.label,"prototype"],site.op.label,site.op.label,2⟩

def Site.capability (site : Site) := Constructors.Callable.method site.method

def Site.descriptor (site : Site) := Descriptor.data (.object site.id) true false true

def prototype (o : Owner) : Object :=
  let p := KeyedTable.prototype o.kind
  let p := p.put (key Keyed.Insert.Op.direct.label) (Site.descriptor ⟨o,.direct⟩)
  p.put (key Keyed.Insert.Op.computed.label) (Site.descriptor ⟨o,.computed⟩)

def method (op : Keyed.Insert.Op) := GeneratorMeta.fn ObjectBox.Brand.function.prototype op.label 2

def realm : World :=
  let nodes := KeyedTable.realm.nodes ++
    [method .direct,method .computed,method .direct,method .computed]
  let h : World := ⟨nodes,{}⟩
  let h := h.setNode (KeyedTable.proto .map) (prototype .map)
  h.setNode (KeyedTable.proto .weakMap) (prototype .weakMap)

def initial : State := {heap := realm}

def asOwner : Brand → Option Owner
  | .map => some .map
  | .weakMap => some .weakMap
  | _ => none

def select (s : State) (id : ObjectId) (op : Keyed.Insert.Op) : Option Site := do
  let b ← KeyedTable.owner s id
  let o ← asOwner b
  let site := Site.mk o op
  KeyedTable.verifyRead s.heap id site.property (.object site.id)
  return site

def Selected (s : State) (id : ObjectId) (op : Keyed.Insert.Op) (site : Site) :=
  KeyedTable.owner s id = some site.owner.kind ∧ site.op = op ∧
    ClassBoxed.Data s.heap id site.property (.object site.id)

def table (s : State) (id : ObjectId) :=
  (s.table id).map fun row => (row.kind,row.entries)

def methods (callable : State → V → Bool)
    (call : State → V → V → List V → Option (KeyedTable.Reply × State)) :
    Keyed.Insert.Methods State :=
  ⟨table,KeyedTable.State.save,KeyedTable.State.reg,callable,call⟩

theorem saved {callable call} : Keyed.Insert.Saves (methods callable call) := by
  intro s id b xs
  change table (s.save id b xs) id = _
  rw [table,KeyedTable.saved];rfl

theorem select_iff {s : State} {id : ObjectId} {op : Keyed.Insert.Op} {site : Site} :
    select s id op = some site ↔ Selected s id op site := by
  constructor
  · intro ok
    obtain ⟨b,owner,more⟩ := unpack ok
    obtain ⟨o,kind,more⟩ := unpack more
    obtain ⟨⟨⟩,prop,done⟩ := unpack more
    cases done
    cases b <;> cases kind <;> exact ⟨owner,rfl,KeyedTable.verify_iff.mp prop⟩
  · rintro ⟨brand,rfl,prop⟩
    refine repack brand (repack (show asOwner site.owner.kind = some site.owner by
      cases site.owner <;> rfl) ?_)
    exact repack (KeyedTable.verify_iff.mpr prop) rfl

theorem non_constructor (site : Site) : ¬ Constructors.Constructible site.capability :=
  Constructors.method_not_constructor site.method

theorem helper_false (site : Site) : Constructors.HelperReturns site.capability false :=
  Constructors.helper_false site.method
end JsProof.Test262.KeyedInsert
