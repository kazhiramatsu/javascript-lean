import Test262NumericPrefixInvoke
import Test262Source

/-!
Closed Script calls have primitive arguments and leave the initial heap
unchanged after each conversion. The right side may be a second call.
SameValue distinguishes zero signs and equates NaNs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericPrefix
open JsProof.Values JsProof.Objects

-- No implicit spelling choice for Number::toString in this profile.
def codec : Strings.Codec := ⟨fun _ => none,fun _ => none,NumericText.toNumber⟩
def flat : Strings.Ops Unit where
  codec := codec
  conversion := ⟨fun _ _ _ => none,fun _ _ => false,fun _ _ _ _ => none⟩
  toPrimitive := 0
  isRegExp := fun _ _ => none

def empty : Heap Unit := ⟨[],()⟩

structure Call where
  op : Op
  value : Datum
  radix : Option Datum
  deriving Repr,DecidableEq,Lean.ToExpr

def Call.r (c : Call) := c.radix.getD .undef

def Call.eval (p : Policy) (c : Call) : Option Number :=
  match run flat p c.op empty (.primitive c.value) (.primitive c.r) with
  | some (.normal n,_) => some n
  | _ => none

def Call.Effect (p : Policy) (c : Call) (y : Number) :=
  Invoked flat p c.op empty (.primitive c.value) (.primitive c.r) (.normal y,empty)

theorem Call.eval_iff : Call.eval p c = some n ↔ Call.Effect p c n := by
  rw [eval,Effect,← invoked_iff]
  constructor
  · intro ok
    split at ok
    next _ t call =>
      cases ok
      exact normalized (invoked_iff.mp call) ▸ call
    next => cases ok
  · intro ok
    rw [ok]

inductive Expected where
  | number (n : Number)
  | call (c : Call)
  deriving Repr,DecidableEq,Lean.ToExpr

def Expected.eval (p : Policy) : Expected → Option Number
  | .number n => some n
  | .call c => c.eval p

def Expected.Effect (p : Policy) : Expected → Number → Prop
  | .number n,x => n = x
  | .call c,x => c.Effect p x

theorem Expected.eval_iff : Expected.eval p e = some n ↔ Expected.Effect p e n := by
  cases e with
  | number m => exact ⟨Option.some.inj,congrArg some⟩
  | call c => exact Call.eval_iff

structure Probe where
  actual : Call
  expected : Expected
  deriving Repr,DecidableEq,Lean.ToExpr

def Probe.check (p : Policy) (q : Probe) : Bool :=
  match q.actual.eval p, q.expected.eval p with
  | some x,some y => x.sameValue y
  | _,_ => false

def Probe.Effect (p : Policy) (q : Probe) : Prop :=
  ∃ n, q.actual.Effect p n ∧ q.expected.Effect p n

theorem Probe.checked : Probe.check p q = true ↔ Probe.Effect p q := by
  rw [Effect]
  have aligned : (∃ x, q.actual.Effect p x ∧ q.expected.Effect p x) ↔
      ∃ x, q.actual.eval p = some x ∧ q.expected.eval p = some x :=
    exists_congr fun _ => and_congr Call.eval_iff.symm Expected.eval_iff.symm
  rw [aligned,check]
  constructor
  · intro ok
    split at ok
    next x y hx hy =>
      have e : x = y := of_decide_eq_true ok
      cases e
      exact ⟨_,hx,hy⟩
    next => cases ok
  · rintro ⟨n,h1,h2⟩
    rw [h1,h2]
    exact decide_eq_true rfl

theorem Probe.every (ok : Probe.Effect reject q) (p : Policy) : Probe.Effect p q := by
  obtain ⟨n,a,b⟩ := ok
  refine ⟨n,Invoked.every a p,?_⟩
  cases eq : q.expected with
  | number _ => rw [eq] at b;exact b
  | call _ => rw [eq] at b;exact Invoked.every b p

structure Program where
  op : Op
  probes : List Probe
  deriving Repr,DecidableEq,Lean.ToExpr

def checked (p : Policy) (a : Program) : Bool :=
  decide (a.probes ≠ []) && a.probes.all (Probe.check p)

def Effects (p : Policy) (a : Program) :=
  a.probes ≠ [] ∧ ∀ q ∈ a.probes, q.Effect p

theorem checked_iff : checked p a = true ↔ Effects p a := by
  rw [checked,Effects,Bool.and_eq_true,decide_eq_true_eq,checked_all]
  exact and_congr Iff.rfl ⟨fun ok q m => Probe.checked.mp (ok q m),
    fun ok q m => Probe.checked.mpr (ok q m)⟩

theorem universal_iff : checked reject a = true ↔ ∀ p, Effects p a := by
  rw [checked_iff]
  exact ⟨fun ok p => ⟨ok.1,fun q m => Probe.every (ok.2 q m) p⟩,fun ok => ok reject⟩

end JsProof.Test262.NumericPrefix
