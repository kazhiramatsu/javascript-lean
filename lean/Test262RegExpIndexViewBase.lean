import Test262RegExpIndexViewRun
import Test262RegExpExecArgumentsObserve

/-! Resolve arrays by references in the returned heap. Only arrays
are allocated from the match result onward. Prototype identities and
array brands are separate observations. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpIndexView
open Objects
open RegExpSteps (ops)
open RegExpMatch (Lookup Resolved resolve resolved)
open Assign (indexKey lengthKey)
open StringScripts (World State)

inductive Base where
  | result | container | pair (n : Nat)
  deriving Repr, Lean.ToExpr

def baseId (r : Reply) : Base → Option ObjectId
  | .result => some r.id
  | .container => r.container
  | .pair n => do
    let j ← r.container
    let (.object i,_) ← StringMutation.read r.heap j (indexKey n) | none
    return i

inductive Ref (r : Reply) : Base → ObjectId → Prop where
  | result : Ref r .result r.id
  | indices : r.container = some j → Ref r .container j
  | pair : r.container = some j → (Lookup.mk j (indexKey n) (.object i)).Read r.heap →
      Ref r (.pair n) i

theorem reference (found : baseId r b = some i) : Ref r b i := by
  cases b with
  | result => cases found;exact .result
  | container => exact .indices found
  | pair n =>
    obtain ⟨j,haveRef,rest⟩ := Assign.bind_some_iff.mp found
    obtain ⟨⟨v,h⟩,seen,done⟩ := Assign.bind_some_iff.mp rest
    have frame := RegExpExecReuse.preserved seen
    subst h
    cases v with
    | primitive | symbol => cases done
    | object k =>
      cases done
      exact .pair haveRef (StringMutation.read_iff.mp seen)

def brands (r : Reply) : Arrays.Brands State where
  array _ i := i == ops.arrayPrototype || decide (r.id ≤ i)
  proxy _ _ := .ordinary

def isArrayAt (r : Reply) (i : ObjectId) :=
  resolve r.heap arrayPath &&
    decide (Arrays.classify (brands r) r.heap (.object i) r.heap.nodes.length = some (.normal true))

theorem array_at (yes : isArrayAt r i = true) :
    Resolved r.heap arrayPath ∧ Arrays.Classifies (brands r) r.heap (.object i) (.normal true) := by
  obtain ⟨path,hit⟩ := Bool.and_eq_true_iff.mp yes
  exact ⟨resolved path,Arrays.classify_sound (of_decide_eq_true hit)⟩

def protoAt (h : World) (i : ObjectId) :=
  resolve h protoPath &&
  match h.node i with
  | some o => decide (o.prototype = some ops.arrayPrototype)
  | none => false

theorem prototype_at (yes : protoAt h i = true) :
    Resolved h protoPath ∧ Lineage.objectGet RegExpKind.boxing h (.object i) =
      some (.normal (.object ops.arrayPrototype),h) := by
  obtain ⟨path,hit⟩ := Bool.and_eq_true_iff.mp yes
  refine ⟨resolved path,?_⟩
  change Lineage.direct h i = _
  split at hit
  next o present => exact Lineage.direct_iff.mpr ⟨o,present,by rw [of_decide_eq_true hit];rfl⟩
  next => cases hit

def visible (r : Reply) (i : ObjectId) (k : Key) :=
  i == r.id && decide (k = RegExpIndices.key)

def owns (r : Reply) (b : Bool) :=
  (ownName r.id).check r.heap &&
  match r.heap.node r.id with
  | none => false
  | some o => decide ((o.own RegExpIndices.key).isSome = b)

theorem owned (ok : owns r b = true) :
    (ownName r.id).Read r.heap ∧
    ∀ conv : Conversion.Operations State,
      OwnCheck.Probe.Checked conv Symbols.Constant.toPrimitive.id (visible r) .hasOwnProperty
        (.object r.id) (GeneratorMeta.str "indices") r.heap (.normal (.primitive (.flag b)),r.heap) := by
  obtain ⟨lookup,hit⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨Lookup.read lookup,fun conv => OwnCheck.Probe.run_iff.mp ?_⟩
  split at hit
  next => cases hit
  next o got =>
    have answer := of_decide_eq_true hit
    have shown : visible r r.id RegExpIndices.key = true := by
      rw [visible,show (r.id == r.id) = true from Nat.beq_refl _];rfl
    change OwnCheck.Probe.inspect (visible r) .hasOwnProperty r.id RegExpIndices.key r.heap = _
    apply OwnCheck.Probe.inspect_iff.mpr
    refine ⟨shown,o,got,?_⟩
    subst b
    cases o.own RegExpIndices.key <;> rfl

end JsProof.Test262.RegExpIndexView
