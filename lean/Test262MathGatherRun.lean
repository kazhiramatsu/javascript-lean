import Test262MathGatherRealm

/-!
Four script shapes expose different observations. A successful counter assertion is accompanied by the full conversion or the precise throwing prefix. Metadata uses the same method binding as the calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathGather
open JsProof.Values JsProof.Objects

inductive Program where
  | emptyObject (g : Bool)
  | metadata (g : Bool) (kind exclude : Text) (length : Nat)
  | increment (g : Bool) (expected : Nat)
  | abrupt (before : List Number) (expected : Nat)
  deriving Repr, Lean.ToExpr

def Program.family : Program → Family
  | .emptyObject g | .metadata g .. | .increment g _ => .extreme g
  | .abrupt .. => .hypot

def Observed : Program → Prop
  | .emptyObject g => ∃ u,
      Called (NumberHooks.ops .left {}) (.extreme g) ordinary [.object 8] (.normal .nan,u) ∧
      u.extra = [⟨.left,.baseValue⟩,⟨.left,.baseString⟩] ∧ u.nodes = ordinary.nodes
  | .metadata g kind exclude n =>
    let world := initial (.extreme g)
    kind = Assignments.ascii (world.typeof (.object 3)) ∧
    exclude ≠ Assignments.ascii (world.typeof (GeneratorMeta.num 2)) ∧ n = 2
  | .increment g n =>
    Called ops (.extreme g) base [.primitive (.number .nan),.object 7] (.normal .nan,after) ∧
    after.extra.calls = [.increment] ∧ after.extra.counter = .ofNat n
  | .abrupt before n =>
    Called ops .hypot base (values before ++ [.object 5,.object 7]) (.throwValue (.object 9),thrown) ∧
    base.node 9 = none ∧ thrown.node 9 = some NumberHooks.harnessError ∧
    Get inert thrown 9 NumberHooks.constructorKey (.object 9) 2 (.normal (.object 4),thrown) ∧
    thrown.extra.calls = [.abort] ∧ thrown.extra.counter = .ofNat n

def Runs (p : Program) := Signature p.family ∧ Observed p

def approved : Program → Bool
  | .emptyObject _ => true
  | .metadata _ kind exclude n =>
    decide (kind = Assignments.ascii "function" ∧ exclude ≠ Assignments.ascii "number" ∧ n = 2)
  | .increment _ n => after.extra.counter.sameValue (.ofNat n)
  | .abrupt _ n => thrown.extra.counter.sameValue (.ofNat n)

theorem checked : approved p = true ↔ Observed p := by
  cases p with
  | emptyObject g => exact ⟨fun _ => plain g,fun _ => rfl⟩
  | metadata g kind exclude n =>
    rw [approved,decide_eq_true_eq]
    rfl
  | increment g n =>
    rw [approved,Number.sameValue_iff]
    exact ⟨fun eq => ⟨counted g,rfl,eq⟩,fun hit => hit.2.2⟩
  | abrupt before n =>
    rw [approved,Number.sameValue_iff]
    exact ⟨fun eq => ⟨stops .hypot before [.object 7],aborted.2.1,aborted.2.2.1,
      aborted.2.2.2.1,rfl,eq⟩,fun hit => hit.2.2.2.2.2⟩

theorem approved_iff : approved p = true ↔ Runs p :=
  ⟨fun ok => ⟨signature p.family,checked.mp ok⟩,fun ok => checked.mpr ok.2⟩

end JsProof.Test262.MathGather
