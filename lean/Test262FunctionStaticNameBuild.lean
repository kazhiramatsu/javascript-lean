import Test262FunctionMemberProjection
import ObjectStringCase

/-! ClassDefinitionEvaluation specialized to one definition. Allocate
the class and its prototype before replacing a configurable static
name slot or installing the distinct prototype member. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionStaticName
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionStorage (infoName)
open FunctionMetadata (Role FunctionValue blank projected Channel)

inductive Behavior where
  | method | getter (result : Text) | setter
  deriving Lean.ToExpr

def Behavior.role : Behavior → Role
  | .method => .data
  | .getter _ => .getter
  | .setter => .setter

def Behavior.code (b : Behavior) : FunctionValue :=
  ⟨.regular,none,match b with | .setter => [⟨"v",none⟩] | _ => [],true⟩

structure Definition where
  binding : String
  staticSide : Bool
  computed : Bool
  behavior : Behavior
  deriving Lean.ToExpr

def classCode : FunctionValue := ⟨.classValue,none,[],true⟩
def ctor := blank.h.nodes.length
def proto := ctor + 1
def hosts : FunctionMetadata.Hosts := ⟨proto,some ctor⟩
def fn := proto + 1
def owner (d : Definition) := if d.staticSide then ctor else proto

def group (d : Definition) :=
  FunctionMetadata.member d.staticSide d.behavior.role (ascii "name") d.behavior.code

def ready (d : Definition) :=
  FunctionMetadata.constructor blank classCode (ascii d.binding)

def build (d : Definition) : Option Store := do
  let (_,_,s) ← ready d
  let t ← (group d).install hosts s
  return projected t

def Built (d : Definition) (h : Store) :=
  ∃ s t, ready d = some (ctor,proto,s) ∧ s.h.nodes.length = fn ∧
    FunctionMetadata.Installation s hosts d.staticSide d.behavior.role (ascii "name")
      d.behavior.code (owner d) t ∧ h = projected t

theorem built {d h} (ok : build d = some h) : Built d h := by
  have selection : hosts.select d.staticSide = some (owner d) := by
    unfold FunctionMetadata.Hosts.select owner
    cases d.staticSide <;> rfl
  have init : ∃ s', ready d = some (ctor,proto,s') ∧ s'.h.nodes.length = fn :=
    ⟨_,rfl,rfl⟩
  obtain ⟨s',setup,n⟩ := init
  rw [build,setup] at ok
  change ((group d).install hosts s').bind (fun u => some (projected u)) = some h at ok
  obtain ⟨t,set,r⟩ := Assign.bind_some_iff.mp ok
  cases r
  exact ⟨s',t,setup,n,FunctionMetadata.installed_member selection rfl set,rfl⟩

theorem lowered :
    Strings.Casing.Transformed .lower (ascii "NAME") (ascii "name") :=
  Strings.Casing.transform_iff.mp (by rfl')

end JsProof.Test262.FunctionStaticName
