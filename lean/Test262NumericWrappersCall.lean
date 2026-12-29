import Test262NumericWrappersPreserved
import Test262CompoundNumbers

/-!
Constructor expressions are evaluated in argument order before the
numeric builtin begins converting values. The same resulting heap is
used for the continuation. The reciprocal expression distinguishes the
two zero signs even when a strict comparison does not.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericWrappers
open JsProof.Values JsProof.Objects
open NumericPrefix (V Op Policy Expected)
open BoxedBrand (Family World)

structure Call where
  op : NumericPrefix.Op
  value : Argument
  radix : Option Argument := none
  deriving Repr,DecidableEq,Lean.ToExpr

def Call.rad (c : Call) := c.radix.getD (.raw .undef)

def Call.eval (c : Call) (h : World) : Option (Number × World) := do
  let (x,t) ← prepare h c.value
  let (r,u) ← prepare t c.rad
  let (.normal v,w) ← NumericPrefix.run ops NumericPrefix.reject c.op u x r | none
  return (v,w)

def Called (c : Call) (h : World) (v : Number) (u : World) : Prop :=
  ∃ x t r, Prepared h c.value x t ∧ Prepared t c.rad r u ∧
    ∀ p, NumericPrefix.Invoked ops p c.op u x r (.normal v,u)

theorem called_iff : Call.eval c h = some (v,u) ↔ Called c h v u := by
  constructor
  · intro ok
    obtain ⟨⟨x,t⟩,first,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨r,w⟩,second,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨done,last⟩,call,ok⟩ := Assign.bind_some_iff.mp ok
    cases done with
    | typeError | throwValue => cases ok
    | normal n =>
      cases ok
      have runs := NumericPrefix.invoked_iff.mp call
      have e : u = w := preserves runs
      cases e
      exact ⟨x,t,r,prepared_iff.mp first,prepared_iff.mp second,fun p => runs.every p⟩
  · rintro ⟨x,t,r,left,right,call⟩
    exact Assign.bind_some_iff.mpr ⟨_,prepared_iff.mpr left,
      Assign.bind_some_iff.mpr ⟨_,prepared_iff.mpr right,
        Assign.bind_some_iff.mpr ⟨_,NumericPrefix.invoked_iff.mpr (call NumericPrefix.reject),rfl⟩⟩⟩

theorem Called.unique (yes : Called c h v t) (also : Called c h w u) : v = w ∧ t = u :=
  Prod.mk.inj (Option.some.inj ((called_iff.mpr yes).symm.trans (called_iff.mpr also)))

theorem Called.first (ok : Called ⟨op,.box f d,none⟩ h v t) :
    ∃ i, Fresh h f d i t ∧ ∀ p,
      NumericPrefix.Invoked ops p op t (.object i) .undef (.normal v,t) := by
  obtain ⟨x,u,r,prep,rad,call⟩ := ok
  change Prepared u (.raw .undef) r t at rad
  cases rad
  obtain ⟨i,rfl,fresh⟩ := prep.fresh
  exact ⟨i,fresh,call⟩

theorem Called.second (ok : Called ⟨.integer,.raw a,some (.box f d)⟩ h v t) :
    ∃ i, Fresh h f d i t ∧ ∀ p,
      NumericPrefix.Invoked ops p .integer t (.primitive a) (.object i) (.normal v,t) := by
  obtain ⟨x,u,r,prep,rad,call⟩ := ok
  cases prep
  change Prepared h (.box f d) r t at rad
  obtain ⟨i,rfl,fresh⟩ := rad.fresh
  exact ⟨i,fresh,call⟩

inductive Flavor where
  | number
  | string
  | reciprocal
  deriving Repr,DecidableEq,Lean.ToExpr

def transform : Flavor → Number → Option Datum
  | .number,n => some (.number n)
  | .string,n => (NumberText.render n).map Datum.text
  | .reciprocal,n => (Compound.ArithmeticNumber.quotient (.ofNat 1) n).map Datum.number

theorem reciprocal : transform .reciprocal .posZero = some (.number .posInfinity) ∧
    transform .reciprocal .negZero = some (.number .negInfinity) := ⟨rfl,rfl⟩

theorem only_nan (hit : transform .string n = some (.text [78,97,78])) : n = .nan := by
  obtain ⟨_,render,eq⟩ := Assign.map_some hit
  cases eq
  have canon := NumberText.injective_up_to_zero render
    (show NumberText.render .nan = some [78,97,78] from rfl)
  unfold NumberText.canonical at canon
  split at canon
  next => cases canon
  next => exact canon

end JsProof.Test262.NumericWrappers
