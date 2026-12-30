import Test262IntlReceiverCallsInvoke
import Test262IntlReceiverCallsClock

/-!
Range methods called through Function.prototype.call with no
remaining arguments. The absent receiver slot stops the operation
before the independent missing-parameter guard can also fail.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlUnboundMethods
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open IntlReceiverCalls (Target scene slots Captured capture captured Times times dateObject world)
open IntlBrand (r plain)

inductive Range where
  | dates | parts
  deriving Repr, Lean.ToExpr, DecidableEq

def Range.api : Range → IntlReceiverCalls.API
  | .dates => .dateRange
  | .parts => .dateRangeParts

def Range.method : Range → Intl.Endpoints.Method
  | .dates => .date
  | .parts => .dateParts

def allowed (t : Target) :=
  decide (t = .literal ∨ t = .clock ∨ t = .ctor ∨ t = .proto)

structure Rejected (a : Range) (x : Target) : Prop where
  early : Intl.Rejects (slots a.api) a.method.service.name x.value [] (scene a.api)
  counter : ∀ (args : List V) (conv : Strings.Ops Unit) (p : ObjectId),
    Intl.Endpoints.run a.method (slots a.api) conv p (scene a.api) x.value args =
      some (.typeError,scene a.api)

theorem failed (a : Range) (x : Target) : Rejected a x := by
  have empty : Intl.initialized (slots a.api) a.method.service.name x.value = false := by
    cases a <;> exact IntlBrand.noSlot _ _
  exact ⟨Intl.reject empty,fun _ _ _ => Intl.Endpoints.before empty ..⟩

structure Borrowed (a : Range) (xs : List Target) : Prop where
  loaded : Captured a.api
  entry : a.api.name = a.method.name ∧ a.api.service = a.method.service
  ordinary : (scene a.api).node 12 = some plain
  date : ∀ now : Dates.CallNow.Reading,
    Times a.api (.finite now.milliseconds) .invalid ∧
    (world a.api (.finite now.milliseconds) .invalid).slot Target.clock.value =
      some (15,.finite now.milliseconds)
  notEmpty : xs.isEmpty = false
  every : ∀ x ∈ xs, allowed x = true ∧ Rejected a x

def checked (a : Range) (xs : List Target) :=
  captured a.api && !xs.isEmpty && xs.all allowed

theorem borrowed {a xs} (ok : checked a xs = true) : Borrowed a xs := by
  rw [checked,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at ok
  exact ⟨capture ok.1.1,by cases a <;> exact ⟨rfl,rfl⟩,by cases a <;> rfl,
    fun now => ⟨times ..,(times ..).left⟩,ok.1.2,
    fun x mem => ⟨(checked_all _ _).mp ok.2 x mem,failed a x⟩⟩
end JsProof.Test262.IntlUnboundMethods
