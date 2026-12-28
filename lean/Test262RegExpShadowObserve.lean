import Test262RegExpShadowCall

/-! Observe the original result even after the surrounding prototype
chain changes. Own-property checks never enumerate or fetch the
property, whereas a field read follows ordinary Get. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpShadow
open Objects
open Values (Datum)
open StringScripts (State World)
open RegExpIndexView (ownName absentName protoAt protoPath prototype_at)
open RegExpMatch (Lookup)

def visible (id : ObjectId) (i : ObjectId) (k : Key) :=
  i == id && decide (k = RegExpUnit.groupsKey)

def owns (i : ObjectId) (heap : World) (b : Bool) :=
  (ownName i).check heap &&
  match heap.node i with
  | none => false
  | some o => decide ((o.own RegExpUnit.groupsKey).isSome = b)

theorem owned (ok : owns i heap b = true) :
    (ownName i).Read heap ∧
    ∀ conv : Conversion.Operations State,
      OwnCheck.Probe.Checked conv Symbols.Constant.toPrimitive.id (visible i) .hasOwnProperty
        (.object i) (GeneratorMeta.str "groups") heap (.normal (.primitive (.flag b)),heap) := by
  obtain ⟨lookup,hit⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨Lookup.read lookup,fun conv => OwnCheck.Probe.run_iff.mp ?_⟩
  split at hit
  next => cases hit
  next o got =>
    have answer := of_decide_eq_true hit
    have shown : visible i i RegExpUnit.groupsKey = true := by
      rw [visible,show (i == i) = true from Nat.beq_refl _];rfl
    change OwnCheck.Probe.inspect (visible i) .hasOwnProperty i RegExpUnit.groupsKey heap = _
    apply OwnCheck.Probe.inspect_iff.mpr
    refine ⟨shown,o,got,?_⟩
    subst b
    cases o.own RegExpUnit.groupsKey <;> rfl


inductive TargetRef where
  | array (key : Key)
  | named (key : Key)
  deriving Lean.ToExpr

def namedValue (h : World) (i : ObjectId) (v : Objects.Value) : TargetRef → Bool
  | .array key => (Lookup.mk i key v).check h
  | .named key => match ref i h with
    | some j => (Lookup.mk j key v).check h
    | none => false

def ValueRead (h : World) (i : ObjectId) (v : Objects.Value) (q : TargetRef) :=
  match q with
  | .array key => (Lookup.mk i key v).Read h
  | .named key => ∃ j, Group i j h ∧ (Lookup.mk j key v).Read h

theorem looked_up (ok : namedValue h i v q = true) : ValueRead h i v q := by
  cases q with
  | array => exact Lookup.read ok
  | named =>
    rw [namedValue] at ok
    split at ok
    next j found => exact ⟨j,reference found,Lookup.read ok⟩
    next => cases ok

inductive Probe where
  | proto
  | own (expected : Bool)
  | property (q : TargetRef) (expected : Datum)
  deriving Lean.ToExpr

def checkProbe (h : World) (i : ObjectId) : Probe → Bool
  | .proto => protoAt h i
  | .own b => owns i h b
  | .property q d => (decide (d ≠ .undef) || absentName.check h) &&
      namedValue h i (.primitive d) q

def Observed (h : World) (i : ObjectId) (p : Probe) : Prop :=
  match p with
  | .proto => RegExpMatch.Resolved h protoPath ∧ Lineage.objectGet RegExpKind.boxing h (.object i) =
      some (.normal (.object RegExpSteps.ops.arrayPrototype),h)
  | .own b => (ownName i).Read h ∧ ∀ conv : Conversion.Operations State,
      OwnCheck.Probe.Checked conv Symbols.Constant.toPrimitive.id (visible i) .hasOwnProperty
        (.object i) (GeneratorMeta.str "groups") h (.normal (.primitive (.flag b)),h)
  | .property q d => (d = .undef → absentName.Read h) ∧ ValueRead h i (.primitive d) q

theorem observed (ok : checkProbe h i p = true) : Observed h i p := by
  cases p with
  | proto => exact prototype_at ok
  | own => exact owned ok
  | property q d =>
    rw [checkProbe] at ok
    obtain ⟨defined,seen⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨fun yes => ?_,looked_up seen⟩
    subst d
    exact Lookup.read defined

end JsProof.Test262.RegExpShadow
