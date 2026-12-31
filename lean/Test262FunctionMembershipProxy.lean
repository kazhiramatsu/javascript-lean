import Test262FunctionMembershipUser
import ObjectProxyQueries
import Test262RegExpParse

/-! A callable proxy can nevertheless supply a non-callable instance hook. The method trap receives the target, symbol key and original proxy receiver and allocates a fresh RegExp value. Only its non-callable identity is observable. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionMembership
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight truth tag Picked ordinary hooks readAt)

namespace Handler
open Proxies.Forward

def before := ((initial.allocate (plainObj [own "get" (.object overrideFn)])).2.allocate fn).2
def after := (before.allocate (plainObj [])).2

def accepts (i : ObjectId) := callable i || decide (i = 16)

def lookup := ordinaryLookup (S:=Unit) FunctionSurface.call (fun _ => accepts) (key "get")
def proxy : Queries Unit where
  links _ i := if i = 16 then .live localFn 15 else .ordinary
  readMethod := lookup
  hasMethod _ _ := none
  accessors := FunctionSurface.call
  trap h f self args := do
    guard (f = overrideFn ∧ self = .object 15)
    guard (args = [.object localFn,.symbol Symbols.Constant.hasInstance.id,.object 16])
    let (i,t) := h.allocate (plainObj [])
    return (.normal (.object i),t)

def op : RelationOrder.InstanceOps Unit :=
  { hooks method (ordinary accepts) with
    handler := fun h i => Proxies.Forward.read proxy tag (.object i) 2 h i }

def Rejected :=
  (RegExpSyntax.literal "/not-callable/").isSome = true ∧
  Picked before 15 (key "get") overrideFn ∧ accepts 16 = true ∧
  Proxies.Forward.Dispatched proxy.links proxy.readMethod
    (getPlain proxy tag (.object 16)) (getTrap proxy tag (.object 16)) 2 before 16
    (.normal (.object 17),after) ∧
  accepts 17 = false ∧
  op.Applied before (.object localFn) (.object 16) (.typeError,after)

end Handler

open Handler Proxies.Forward in
theorem Handler.rejected : Handler.Rejected := by
  have trap : op.handler before 16 = some (.normal (.object 17),after) := by rfl'
  exact ⟨by rfl',get_iff.mpr rfl,rfl,through_iff.mp trap,rfl,
    RelationOrder.InstanceOps.run_iff.mp (RelationOrder.InstanceOps.noncallable trap rfl)⟩

end JsProof.Test262.FunctionMembership
