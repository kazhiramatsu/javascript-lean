import Test262RegExpIndexViewBase

/-! Each projected primitive comes from a data slot of the current
array. Require a real own undefined descriptor for a missing capture,
so a hole alone cannot stand in for an unmatched group. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpIndexView
open Objects
open Values (Text Datum)
open StringScripts (World State)
open RegExpMatch (Lookup Resolved)
open RegExpSteps (ops)
open RegExpExecArguments (read Saw saw)
open Assign (indexKey lengthKey)

def absent (h : World) (i n : Nat) :=
  absentName.check h &&
  (Lookup.mk i (indexKey n) .undef).check h &&
  match h.node i with
  | some o => decide (o.own (indexKey n) = some (.fresh .undef))
  | none => false

def Absent (h : World) (i n : Nat) :=
  absentName.Read h ∧ (Lookup.mk i (indexKey n) .undef).Read h ∧
  ∃ o, h.node i = some o ∧ o.own (indexKey n) = some (.fresh .undef)

theorem absent_slot (ok : absent h i n = true) : Absent h i n := by
  obtain ⟨both,slot⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨name,seen⟩ := Bool.and_eq_true_iff.mp both
  split at slot
  next o node => exact ⟨Lookup.read name,Lookup.read seen,o,node,of_decide_eq_true slot⟩
  next => cases slot

def lengths (h : World) (i j : ObjectId) :=
  match StringMutation.read h i lengthKey with
  | some (.primitive d,_) => read h j lengthKey d
  | _ => false

def EqualLengths (h : World) (i j : ObjectId) :=
  ∃ d, (Lookup.mk i lengthKey (.primitive d)).Read h ∧ Saw h j lengthKey d

theorem equal_lengths (ok : lengths h i j = true) : EqualLengths h i j := by
  unfold lengths at ok
  split at ok
  next d t hit =>
    have eq := RegExpExecReuse.preserved hit
    subst t
    exact ⟨d,StringMutation.read_iff.mp hit,saw ok⟩
  next => cases ok

def typeOf (h : World) (i n : Nat) (s : Text) :=
  match StringMutation.read h i (indexKey n) with
  | some (.primitive d,_) =>
    decide (IntrinsicType.typeOf (fun _ => false) (.primitive d) = Objects.Value.primitive (.text s))
  | _ => false

def Typed (h : World) (i n : Nat) (s : Text) :=
  ∃ d, (Lookup.mk i (indexKey n) (.primitive d)).Read h ∧
    ∀ calls, IntrinsicType.typeOf calls (.primitive d) = Objects.Value.primitive (.text s)

theorem typed (ok : typeOf h i n s = true) : Typed h i n s := by
  unfold typeOf at ok
  split at ok
  next d t hit =>
    have eq := RegExpExecReuse.preserved hit
    subst t
    refine ⟨d,StringMutation.read_iff.mp hit,?_⟩
    intro calls
    have same := of_decide_eq_true ok
    cases d <;> exact same
  next => cases ok

inductive Action where
  | prototype | array
  | missing (n : Nat)
  | length (n : Nat)
  | count
  | point (index n : Nat)
  | kind (index : Nat) (name : Text)
  deriving Repr, Lean.ToExpr

def inspect (r : Reply) (i : ObjectId) : Action → Bool
  | .prototype => protoAt r.heap i
  | .array => isArrayAt r i
  | .missing n => absent r.heap i n
  | .length n => read r.heap i lengthKey (.number (.ofNat n))
  | .count => lengths r.heap i r.id
  | .point atIndex n => read r.heap i (indexKey atIndex) (.number (.ofNat n))
  | .kind atIndex name => typeOf r.heap i atIndex name

def Inspected (r : Reply) (i : ObjectId) : Action → Prop
  | .prototype => Resolved r.heap protoPath ∧
      Lineage.objectGet RegExpKind.boxing r.heap (.object i) =
        some (.normal (.object ops.arrayPrototype),r.heap)
  | .array => Resolved r.heap arrayPath ∧
      Arrays.Classifies (brands r) r.heap (.object i) (.normal true)
  | .missing n => Absent r.heap i n
  | .length n => Saw r.heap i lengthKey (.number (.ofNat n))
  | .count => EqualLengths r.heap i r.id
  | .point atIndex n => Saw r.heap i (indexKey atIndex) (.number (.ofNat n))
  | .kind atIndex name => Typed r.heap i atIndex name

theorem inspected (ok : inspect r i q = true) : Inspected r i q := by
  cases q with
  | prototype => exact prototype_at ok
  | array => exact array_at ok
  | missing => exact absent_slot ok
  | length | point => exact saw ok
  | count => exact equal_lengths ok
  | kind => exact typed ok

end JsProof.Test262.RegExpIndexView
