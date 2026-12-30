import Test262IntlSegmentStringRealm
import Test262IntlReceiverCallsOuter
import Test262IntlConstructionFacts

/-!
The selected methods, their function objects and both argument aggregates live together in one realm. The original prototype has no PluralRules instance slot. A fresh instance has one. The two function-table properties preserve their creation order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralMembers
open Values Objects


open IntlConstruction (initial plain objectProto functionProto ctor proto calls bound selected Selected
  Proper proper access reads instanceOf classPrototype toStringId callId)
open Intl.ResultTable (Payload result)
open GeneratorMeta (V Store key ascii str num flag fn hidden)

inductive Method where
  | select | resolved
  deriving Repr, Lean.ToExpr, DecidableEq

def Method.name : Method → String
  | .select => "select"
  | .resolved => "resolvedOptions"

def Method.id : Method → ObjectId
  | .select => 11
  | .resolved => 12

def Method.site (m : Method) : IntlBrand.Site := ⟨"PluralRules",m.name,false,false⟩
def fields := [ascii "select",ascii "resolvedOptions"]
def payload : Payload := fun s => if s = ascii "select" then .object 11 else .object 12
def functions := result payload fields
def targets : List V := [.undef,.primitive .null,flag true,num 0,str "PluralRules",.object 20,.object 19]

def root : Object := {properties:=[hidden "toString" (.object toStringId) true,
  hidden "valueOf" (.object 13) true]}

def holder := ((classPrototype .plural).put (key "select") (.data (.object 11) true false true)).put
  (key "resolvedOptions") (.data (.object 12) true false true)

def frame : Store :=
  let h := ((initial .plural).setNode objectProto root).setNode proto holder
  let h := (h.allocate (fn functionProto "select" 1)).2
  let h := (h.allocate (fn functionProto "resolvedOptions" 0)).2
  let h := (h.allocate (fn functionProto "valueOf" 0)).2
  let h := (h.allocate functions).2
  let h := (h.allocate (ArrayCallback.Dense.buffer (some 16) targets)).2
  let h := (h.allocate IntlSegmentString.parent).2
  let h := (h.allocate (fn functionProto "toString" 0)).2
  let h := (h.allocate (fn functionProto "join" 1)).2
  let h := (h.allocate plain).2
  (h.allocate (ArrayCallback.Dense.buffer (some 16) [])).2

def allocated := (frame.allocate (ConstructorRealm.instanceObject proto)).2

theorem live : Selected .plural frame := selected (by kernel_rfl)
theorem properInstance : Proper .plural .omitted frame 21 allocated := proper live (by kernel_rfl)

def slots := Intl.register (fun _ _ => false) 21 .plural

structure Instance : Prop where
  valid : Proper .plural .omitted frame 21 allocated
  different : proto ≠ 21
  receiver : Intl.initialized slots "PluralRules" (.object 21) = true
  denied : ∀ args, Intl.Rejects slots "PluralRules" (.object proto) args allocated

theorem instanceReady : Instance := by
  exact ⟨properInstance,by decide,Intl.initialized_here _ _ _,fun _ => Intl.reject (by kernel_rfl)⟩

structure Builtins : Prop where
  start : Selected .plural frame
  object : access frame IntlConstruction.global (key "Object") (.object IntlConstruction.objectCtor)
  expected : access frame IntlConstruction.objectCtor (key "prototype") (.object objectProto)
  extensible : IntrinsicIntegrity.API.extensible.exec Integrity.ordinary frame (.object proto) =
    some (.normal (flag true),frame)
  parent : ∀ realm, Lineage.objectGet realm frame (.object proto) = some (.normal (.object objectProto),frame)

theorem standard : Builtins := by
  refine ⟨live,?_,?_,?_,?_⟩
  · apply reads;kernel_rfl
  · apply reads;kernel_rfl
  · exact IntrinsicIntegrity.Open.executed ⟨holder,rfl,rfl⟩ .extensible
  · intro realm
    rw [Lineage.object_agrees]
    exact Lineage.direct_iff.mpr ⟨holder,rfl,rfl⟩

structure Stored (m : Method) : Prop where
  spec : m.site.Listed
  member : access frame proto (key m.name) (.object m.id)
  localRead : access frame 14 (key m.name) (.object m.id)
  invocation : access frame m.id (key "call") (.object callId)

theorem stored (m) : Stored m := by
  refine ⟨IntlBrand.listed ?_,?_,?_,?_⟩
  · cases m <;> kernel_rfl
  all_goals apply reads; cases m <;> kernel_rfl

end JsProof.Test262.IntlPluralMembers
