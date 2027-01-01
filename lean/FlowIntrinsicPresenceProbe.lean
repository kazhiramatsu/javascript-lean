import FlowIntrinsicHeap
import FlowObjectEffect
import Test262OwnCheckRules

/-!
Shared instructions for Object.hasOwn and the two prototype
queries. The static form boxes before key conversion. The prototype
forms convert first. Each abrupt completion exits the remaining
instructions with its updated heap. The final inspection reads the
descriptor itself, so it cannot invoke the property's accessor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.OwnProbeComposition
open Objects OwnCheck IntrinsicPlans
open GeneratorMeta (V flag)
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.ObjectEffect (lift next atomic chain)
variable {S : Type} {sys : Machine S} {h t u : Heap S} {i : ObjectId}
  {k : Key} {recv input : V} {sym : SymbolId} {vis : Probe.Visible}
  {api : OwnCheck.API} {ops : Conversion.Operations S} {out : Objects.Completion V}

def convert (ops : Conversion.Operations S) (sym : SymbolId) (input : V) :
    Code S (Objects.Completion Key) :=
  next (lift (fun h => Conversion.Exotic.run ops sym h (some .string) input))
    fun primitive => lift (Probe.asKey primitive)

theorem converted :
    Implements sys (convert ops sym input) (fun h => Probe.toKey ops sym h input) :=
  chain (atomic _) fun _ => atomic _

def inspect (vis : Probe.Visible) (api : OwnCheck.API) (i : ObjectId) (k : Key) :
    Code S (Objects.Completion V) :=
  if vis i k then (node i).bind fun obj => .done (.normal (flag (Probe.answer api (obj.own k))))
  else .blocked "property outside the represented intrinsic keys"

theorem inspected : Implements sys (inspect vis api i k) (Probe.inspect vis api i k) := by
  intro h result t
  rw [Probe.inspect_iff,inspect]
  cases shown : vis i k with
  | false =>
    constructor
    · intro bad; cases bad
    · intro bad; have yes := bad.1; rw [shown] at yes; cases yes
  | true =>
    rw [ite_eq_left rfl,observe_iff]
    constructor
    · rintro ⟨obj,ok,last⟩
      cases last
      exact ⟨shown,obj,ok,rfl⟩
    · rintro ⟨_,obj,ok,eq⟩
      cases eq
      exact ⟨obj,ok,.done⟩

def invoke (ops : Conversion.Operations S) (sym : SymbolId) (vis : Probe.Visible)
    (api : OwnCheck.API) (recv input : V) : Code S (Objects.Completion V) :=
  match api with
  | .hasOwn =>
    next (lift (fun h => Probe.box h recv)) fun i =>
      next (convert ops sym input) fun k => inspect vis api i k
  | .hasOwnProperty | .propertyIsEnumerable =>
    next (convert ops sym input) fun k =>
      next (lift (fun h => Probe.box h recv)) fun i => inspect vis api i k

theorem invoked : Implements sys (invoke ops sym vis api recv input)
    (Probe.run ops sym vis api recv input) := by
  cases api with
  | hasOwn => exact chain (atomic _) fun _ => chain converted fun _ => inspected
  | hasOwnProperty | propertyIsEnumerable =>
    exact chain converted fun _ => chain (atomic _) fun _ => inspected

theorem invoke_iff : Runs sys (invoke ops sym vis api recv input) h out t ↔
    Probe.Checked ops sym vis api recv input h (out,t) :=
  invoked.trans Probe.run_iff

theorem trace_iff : Trace (invoke ops sym vis api recv input) h out t ↔
    Probe.Checked ops sym vis api recv input h (out,t) :=
  IntrinsicPlans.trace_iff.trans invoke_iff

end JsProof.Test262.OwnProbeComposition
