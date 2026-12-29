import Test262GeneratorAwaitFrame
import Test262GeneratorEnter
import ObjectAssignmentEnv

/-!
Script global records. A declared var has a permanent writable
data property. Sloppy assignment through an unresolved reference
creates a configurable own property. No with or direct eval can
invalidate the projected name search.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorAwait
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (fn generatorBase functionProto link prototypeObject)
open LiteralMethod (initial read save record globalId)

open Objects.Compound.Env (Context Record Resolves resolve_iff)
open GeneratorMeta (ascii)
open GeneratorEnter (calls)

def scope : List Record := [.object globalId false]

def ctx (strict : Bool) (name : String) : Context LiteralMethod.Memory where
  name := ascii name
  strict := strict
  unscopables := 0
  calls := calls
  load _ _ := none
  store _ _ _ := none
  referenceError h := h.allocate {prototype := some GeneratorMeta.objectProto} |>.map .object id

def write (strict : Bool) (name : String) (v : V) :=
  Objects.Assignment.Env.actions (ctx strict name) globalId scope fun h _ => some (.normal v,h)

def set (strict : Bool) (name : String) (v : V) (h : World) : Option World := do
  let (.normal _,t) ← Objects.Assignment.run (write strict name v) h | none
  return t

def object (name : String) (v : V) (config : Bool) : Object :=
  LiteralMethod.fresh.put (key name) (.data v true true config)

def inserted (v : V) := initial.setNode globalId (object "yield" v true)

theorem unbound : Resolves (ctx false "yield") initial scope (.normal none,initial) :=
  resolve_iff.mp rfl

theorem creates (v : V) :
    Objects.Assignment.Executes (write false "yield" v) initial (.normal v,inserted v) := by
  apply Objects.Assignment.run_iff.mp
  exact Objects.Assignment.Env.implicit_global unbound rfl rfl (set_iff.mpr rfl)

def implicitWrite (x : V) := set false "yield" x initial

theorem loose (x : V) :
    implicitWrite x = some (inserted x) ∧
    LiteralMethod.own (inserted x) globalId (key "yield") = some (.data x true true true) := by
  have wrote := Objects.Assignment.run_iff.mpr (creates x)
  rw [implicitWrite,set,wrote]
  exact ⟨rfl,rfl⟩

def declared := initial.setNode globalId (object "await" .undef false)

theorem bound (strict : Bool) :
    Resolves (ctx strict "await") declared scope
      (.normal (some (.object globalId false)),declared) := resolve_iff.mp rfl

def readGlobal (h : World) : Option V := do
  let (.normal v,_) ← Objects.get calls h globalId (key "await") (.object globalId)
    h.nodes.length | none
  return v

theorem permanent (strict : Bool) (v : V) :
    Objects.Assignment.Executes (write strict "await" v) declared
      (.normal v,declared.setNode globalId (object "await" v false)) :=
  Objects.Assignment.run_iff.mp (by cases strict <;> rfl)

end JsProof.Test262.GeneratorAwait
