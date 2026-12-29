import ObjectArrayIndexEntry
import Test262ArrayLengthRestoreRead

/-! A pair of ordinary empty functions is installed as an array
accessor through an enumerable descriptor bag. The loop only tests
its string key and ownership. No array element is read. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHiddenIndex
open Values Objects Objects.ForIn
open Objects.Properties (Field)
open EnumerateOwnFlag (standard fresh CallsQuery dispatch dispatched)

structure Program where
  index : Nat
  enumerable : Option Bool
  configurable : Bool
  query : Text
  deriving Repr, Lean.ToExpr

def Program.key (p : Program) := Assign.indexKey p.index

def Program.attributes (p : Program) : Object :=
  let a := (fresh.put Field.setter.key (.fresh (.object 7))).put Field.getter.key (.fresh (.object 8))
  let a := a.put Field.configurable.key (.fresh (.primitive (.flag p.configurable)))
  match p.enumerable with
  | none => a
  | some b => a.put Field.enumerable.key (.fresh (.primitive (.flag b)))

def Program.initial (p : Program) : Heap Unit :=
  ⟨[standard,Arrays.build (some 6) 0 [],p.attributes,
    fresh.put p.key (.fresh (.object 2)),{},{},Arrays.build (some 0) 0 [],{},{}],()⟩

def hooks : Properties.Hooks Unit :=
  ⟨fun _ _ _ h => (.normal (.primitive .undef),h),fun _ i => i == 7 || i == 8⟩

def Program.accessor (p : Program) :=
  Descriptor.accessor (some 8) (some 7) (p.enumerable.getD false) p.configurable

def observe (p : Program) : Option Bool := do
  let h ← Arrays.IndexEntry.apply hooks 4 p.initial 1 p.key (.bag 3)
  let o ← dispatch h 1 .owns
  let (keys,_) ← run still 16 h (start 1)
  return decide (o.own p.key = some p.accessor) &&
    decide (Arrays.lengthOf o = some (p.index+1,true)) &&
    decide (ForInGuard.count o p.query keys = 0)

def check (p : Program) := decide (observe p = some true)

def Verified (p : Program) : Prop :=
  ∃ h o ks, Arrays.IndexEntry.Applied hooks 4 p.initial 1 p.key (.bag 3) h ∧
    CallsQuery h 1 .owns o ∧ o.own p.key = some p.accessor ∧
    Arrays.lengthOf o = some (p.index+1,true) ∧
    Walk still h (start 1) ks h ∧ ks.Nodup ∧
    (∀ k, k ∈ ks ↔ Visible h (some 1) k) ∧
    ∀ k ∈ ks, k = p.query → (o.own (.string p.query)).isSome = false

theorem verified {p} (ok : check p = true) : Verified p := by
  have result : observe p = some true := of_decide_eq_true ok
  obtain ⟨h,defined,rest⟩ := unpack result
  obtain ⟨o,method,rest⟩ := unpack rest
  obtain ⟨⟨ks,t⟩,ran,done⟩ := unpack rest
  have walk := sound ran
  cases walk.unchanged
  obtain ⟨facts,never⟩ := Bool.and_eq_true_iff.mp (Option.some.inj done)
  obtain ⟨own,size⟩ := Bool.and_eq_true_iff.mp facts
  refine ⟨h,o,ks,Arrays.IndexEntry.apply_iff.mp defined,dispatched method,
    of_decide_eq_true own,of_decide_eq_true size,walk,walk.once,(walk.exact 1).2.2,?_⟩
  rintro k member rfl
  have zero : ForInGuard.count o p.query ks = 0 := of_decide_eq_true never
  have visible := ((walk.exact 1).2.2 p.query).mp member
  cases hit : (o.own (.string p.query)).isSome with
  | false => rfl
  | true =>
    have one := (ForInGuard.tally o walk p.query).2.mpr ⟨visible,hit⟩
    rw [zero] at one
    cases one

end JsProof.Test262.ArrayHiddenIndex
