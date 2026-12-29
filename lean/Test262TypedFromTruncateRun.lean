import Test262TypedFromTruncateRealm
import ObjectTypedConstruction

/-!
The built-in constructor allocates a fresh view followed by its
fresh 12-byte ArrayBuffer. The remaining successful actions allocate
nothing. Their two identifiers are therefore the final two slots.
Their presence, count and liveness are rechecked at relevant steps.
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

open TypedArrays.Construction (Geometry Argument Constructs)
open TypedFromEdit (concreteParent)
open TypedStaticEdit (fresh)

def target (h : Memory) := h.nodes.length - 2
def geometry : Geometry := ⟨none,3⟩
def record (h : Memory) := geometry.witness .int32 (target h)
def layout (le : Bool) (h : Memory) : TypedArrayWrite.Layout :=
  ⟨target h,(record h).view,le⟩

def fallback : ConstructorRealm.Default := fun _ => concreteParent
def ctorOps (h : Memory) : ConstructorRealm.Ops State :=
  ⟨ArraySize.inert,fun _ => none,h.nodes.length⟩

def made (t : Memory) (args : List V) :=
  emit {t with extra:={t.extra with dest:=fresh 12 12}} (.built args)

def construct (h : Memory) (id : ObjectId) (args : List V) :
    Option (Outcome State V) := do
  guard (decide (id = typed ∧ args = [number 3]))
  let (.normal w,t) ← TypedArrays.Construction.run (ctorOps h) .int32 fallback
    (some id) (.count 3) h | none
  guard (decide (w = record t))
  return (.normal (.object (target t)),made t args)

theorem fresh_view {h t id args r} (ok : construct h id args = some (r,t)) :
    id = typed ∧ args = [number 3] ∧ ∃ g, Constructs (ctorOps h) .int32 fallback
      id (.count 3) h (.normal (record g),g) ∧ r = .normal (.object (target g)) ∧
      t = made g args := by
  obtain ⟨_,check,next⟩ := unpack ok
  obtain ⟨same,params⟩ := of_decide_eq_true (guarded check)
  obtain ⟨⟨u,g⟩,ran,rest⟩ := unpack next
  cases u with
  | normal w =>
    obtain ⟨_,test,last⟩ := unpack rest
    have eq := of_decide_eq_true (guarded test)
    subst w
    cases last
    exact ⟨same,params,g,TypedArrays.Construction.run_iff.mp ran,rfl,rfl⟩
  | _ => cases rest

def ops (p : Program) (le : Bool) : Ops State :=
  {(TypedFromEdit.ops q le) with
    constructor:=fun _ i => decide (i = typed)
    construct:=construct
    slots:=fun h i => if i = target h then some (record h).view else none
    put:=fun h => TypedStaticEdit.put (methods p) (layout le h) h}

def context : Context := ⟨.object typed,q.args⟩
def invoke (p : Program) (le : Bool) := run context (ops p le) 40 (initial p) .start

theorem written {p le h id k x r t}
    (ok : (ops p le).put h id k x = some (r,t)) :
    TypedStaticEdit.Committed (methods p) (layout le h) h id k x r t :=
  TypedStaticEdit.committed rfl ok

def order (p : Program) : List Event :=
  [.opened,.advanced (some (number p.left)),.advanced (some (.object box)),
   .advanced (some (number p.right)),.advanced none,.built [number 3],
   .written 0 (number p.left) (.live 12),.edited (some p.truncate),
   .written 1 (.object box) (.live 12),.written 2 (number p.right) (.live 12)]

def removed (h : Memory) : Bool :=
  match h.node src with
  | none => false
  | some o =>
    decide (o.own lengthKey = some (Arrays.lengthDesc 0 true) ∧
      o.own (indexKey 0) = none ∧ o.own (indexKey 1) = none ∧ o.own (indexKey 2) = none)

def Emptied (h : Memory) := ∃ o, h.node src = some o ∧
  o.own lengthKey = some (Arrays.lengthDesc 0 true) ∧
  o.own (indexKey 0) = none ∧ o.own (indexKey 1) = none ∧ o.own (indexKey 2) = none

theorem emptied {h : Memory} (ok : removed h = true) : Emptied h := by
  rw [removed] at ok
  cases found : h.node src with
  | none => rw [found] at ok;cases ok
  | some o => rw [found] at ok;exact ⟨o,found,of_decide_eq_true ok⟩
end JsProof.Test262.TypedFromTruncate
