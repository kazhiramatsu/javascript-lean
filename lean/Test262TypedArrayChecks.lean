import Test262TypedArrayInstance

/-! Apply propertyHelper.js to each concrete data property. Numeric
probes use one step towards zero, including on BYTES_PER_ELEMENT. An
object or string receives the alternate text. The probe reverts a
successful write before testing actual deletion. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayChecks
open Objects TypedArrays TypedArrayBrands TypedArrayFamily

structure Target where
  kind : Element
  side : Side
  key : Member
  deriving Repr, DecidableEq, Lean.ToExpr

def Target.owner (t : Target) := address t.side t.kind
def Target.keyValue (t : Target) := TypedArrayProperties.propertyKey t.key
def Target.property (t : Target) := field t.side t.key
def Target.heap (t : Target) := projection t.kind t.side t.key

def trial (kind : Element) : Field → V
  | .width => number (kind.bytes - 1)
  | .length => number 2
  | _ => string "unlikelyValue"

private theorem number_distinct {m n : Nat} (a : m ≤ 2^53) (b : n ≤ 2^53) (neq : m ≠ n) :
    number m ≠ number n := by
  intro eq
  exact neq (Values.Number.natural_injective a b (Values.Datum.number.inj (Value.primitive.inj eq)))

theorem width_distinct (kind : Element) :
    number kind.bytes ≠ trial kind .width := by
  have bound : kind.bytes ≤ 2^53 := by cases kind <;> decide
  exact number_distinct bound (Nat.le_trans (Nat.sub_le _ _) bound)
    (Nat.ne_of_gt (Nat.sub_lt kind.positive (Nat.zero_lt_succ 0)))

theorem name_distinct (kind : Element) :
    string kind.name ≠ trial kind .name := by cases kind <;> decide

def Probe (call : Calls S) (h : Heap S) (t : Target) (f : Field) : Prop :=
  let i := t.owner
  let k := t.keyValue
  let attempt := trial t.kind f
  match f.descriptor t.kind with
  | .data old false false false => Constants.FrozenProbe call h i k old attempt
  | .data old writable false true => ∃ after, Properties.Probed call h i k old attempt writable after
  | _ => False

theorem run {t : Target} {f : Field} {h : Heap S} {o : Object}
    (node : h.node t.owner = some o)
    (present : o.own t.keyValue = some (f.descriptor t.kind)) (call : Calls S) :
    Probe call h t f := by
  cases f with
  | width => exact Constants.frozen_probe call node present (width_distinct t.kind)
  | prototype => exact Constants.frozen_probe call node present (fun bad => by cases bad)
  | constructor => exact Properties.probed call node present (fun bad => by cases bad)
  | name => exact Properties.probed call node present (name_distinct t.kind)
  | length => exact Properties.probed call node present (number_distinct (m := 3) (n := 2)
      (by decide) (by decide) (by decide))

theorem own_at {t : Target} {f : Field} (known : t.property = some f) :
    (holderNode t.kind t.side t.key).own t.keyValue = some (f.descriptor t.kind) := by
  change field t.side t.key = some f at known
  rw [Target.keyValue,own_key,own,known];rfl

structure Passed (t : Target) (expected : BuiltinProbe.Expectation) (f : Field) : Prop where
  selected : t.property = some f
  agreement : BuiltinProbe.Matches expected (f.descriptor t.kind)
  declared : (holderNode t.kind t.side t.key).own t.keyValue = some (f.descriptor t.kind)
  effects : ∀ call : Calls Unit, Probe call t.heap t f

def check (t : Target) (expected : BuiltinProbe.Expectation) : Bool :=
  match t.property with
  | none => false
  | some f => BuiltinProbe.agrees expected (f.descriptor t.kind)

theorem passed_iff {t : Target} {e : BuiltinProbe.Expectation} :
    check t e = true ↔ ∃ f, Passed t e f := by
  constructor
  · intro yes
    rw [check] at yes
    cases hit : t.property with
    | none => rw [hit] at yes;cases yes
    | some f =>
      rw [hit] at yes
      exact ⟨f,hit,BuiltinProbe.agrees_iff.mp yes,own_at hit,
        run (t := t) (f := f) (holder_node _ _ _) (own_at hit)⟩
  · rintro ⟨f,ok⟩
    rw [check,ok.selected]
    exact BuiltinProbe.agrees_iff.mpr ok.agreement

theorem Passed.read {t : Target} {f : Field}
    {v : V} {w en c : Bool}
    (ok : Passed t (.data (some v) w en c) f) (call : Calls Unit) :
    Get call t.heap t.owner t.keyValue (.object t.owner) 1 (.normal v,t.heap) := by
  have agree := ok.agreement
  generalize eq : f.descriptor t.kind = d at agree
  cases agree with
  | data valid =>
    cases valid with
    | inl impossible => cases impossible
    | inr supplied =>
      cases supplied
      exact ⟨_,.own (holder_node _ _ _) (ok.declared.trans (congrArg some eq)),.data⟩

end JsProof.Test262.TypedArrayChecks
