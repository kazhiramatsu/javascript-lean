import Test262ShadowEvalInner

/-!
All recognized scripts are independent of prior declarations.
A script may declare fn, but no supported expression reads it,
and repeated fresh declarations are permitted. Error comparison
uses the actual constructor in the realm that supplied evaluate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowEval
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ShadowBase (V num str fresh initial realm validate)
open ErrorIdentity (Target Kind)
open ShadowGate (host hooks marked receiver)

inductive Input where
  | foreignReceiver (s : Text)
  | number
  | script (s : Text)
  deriving Repr, Lean.ToExpr

def respond (foreign : Bool) : Input → Option Answer
  | .number | .foreignReceiver _ => some (.error foreign .typeError)
  | .script s => (inner s).map (evaluate foreign)

inductive Responded (foreign : Bool) : Input → Answer → Prop where
  | invalid : ShadowGate.InvalidReceiver .evaluate (.primitive (.text s)) .undef →
      Identifies foreign .typeError →
      Responded foreign (.foreignReceiver s) (.error foreign .typeError)
  | input : ShadowGate.Checked marked hooks host receiver (num 1) .undef .evaluate false
      (.typeError,host) → Identifies foreign .typeError →
      Responded foreign .number (.error foreign .typeError)
  | eval : ShadowGate.Checked marked hooks host receiver (.primitive (.text s)) .undef
      .evaluate false (.normal (.eval s),host) →
      inner s = some b → Evaluated foreign b result →
      Responded foreign (.script s) result

theorem responded_iff : respond foreign x = some out ↔ Responded foreign x out := by
  constructor
  · intro ok
    cases x with
    | foreignReceiver => cases ok;exact .invalid (ShadowGate.invalid _ _ _) (identifies _ _)
    | number => cases ok;exact .input (.source rfl rfl) (identifies _ _)
    | script s =>
      rw [respond] at ok
      obtain ⟨b,hit,e⟩ := Assign.map_some ok
      exact .eval (.code rfl rfl) hit (evaluate_iff.mp e)
  · intro ok
    cases ok with
    | invalid | input => rfl
    | eval _ read ran => rw [respond,read,Option.map_some,evaluate_iff.mpr ran]

inductive Expected where
  | same (x : Datum)
  | nan
  | error (foreign : Bool) (kind : Failure)
  deriving Repr, Lean.ToExpr

def accepts : Expected → Answer → Bool
  | .same x,.value y => Harness.same y x
  | .nan,.value y => NumberOps.isNaN y
  | .error a x,.error b y => decide (constructorId a x = constructorId b y)
  | _,_ => false

def Expected.answer : Expected → Answer
  | .same x => .value x
  | .nan => .value (.number .nan)
  | .error b y => .error b y

theorem accepts_iff : accepts e a = true ↔ a = e.answer := by
  cases e <;> cases a <;>
    simp only [accepts,Expected.answer,Harness.same_iff,NumberOps.isNaN_iff,
      Answer.value.injEq,Answer.error.injEq,decide_eq_true_eq,distinct_errors,
      Bool.false_eq_true,reduceCtorEq]
  exact ⟨fun ⟨h,k⟩ => ⟨h.symm,k.symm⟩,fun ⟨h,k⟩ => ⟨h.symm,k.symm⟩⟩

structure Claim where
  input : Input
  expected : Expected
  deriving Repr, Lean.ToExpr

def passes (foreign : Bool) (claim : Claim) :=
  match respond foreign claim.input with
  | none => false
  | some a => accepts claim.expected a

theorem passes_iff : passes f c = true ↔ Responded f c.input c.expected.answer := by
  rw [← responded_iff,passes]
  cases respond f c.input with
  | none => exact ⟨fun h => (by cases h),fun h => (by cases h)⟩
  | some a => exact accepts_iff.trans ⟨congrArg some,Option.some.inj⟩

inductive Seen (foreign : Bool) : List Claim → Prop where
  | nil : Seen foreign []
  | cons : Responded foreign c.input c.expected.answer → Seen foreign cs → Seen foreign (c::cs)

theorem seen_iff : cs.all (passes f) = true ↔ Seen f cs := by
  induction cs with
  | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons c cs ih =>
    rw [List.all_cons,Bool.and_eq_true,passes_iff,ih]
    exact ⟨fun ⟨x,y⟩ => .cons x y,fun h => by cases h with | cons a b => exact ⟨a,b⟩⟩

theorem Seen.each (ok : Seen f xs) (seen : x ∈ xs) : Responded f x.input x.expected.answer := by
  induction ok with
  | nil => cases seen
  | cons c _ ih =>
    cases seen with
    | head => exact c
    | tail _ h => exact ih h

structure Program where
  foreign : Bool
  kind : Text
  claims : List Claim
  deriving Repr, Lean.ToExpr

def approved (other : Bool) (p : Program) :=
  decide (p.foreign = other ∧ p.kind = ascii "function") &&
    !p.claims.isEmpty && p.claims.all (passes other)

/-- The empty argument array is a fresh helper value. Reflect.construct
selects the foreign intrinsic as both target and newTarget, collects no
arguments and preserves the pre-call projection for the allocation. -/
def Reflected :=
  ∀ build, Reflection.Construct.run (GlobalConstructor.enabled true)
    GlobalConstructor.ops 0 build (GlobalConstructor.initial true)
    (.object ShadowBase.Site.ctor.id) (.object GlobalConstructor.arrayId) none =
    (build (GlobalConstructor.initial true) ShadowBase.Site.ctor.id []
      ShadowBase.Site.ctor.id).map (Outcome.map Objects.Value.object)

theorem reflected : Reflected := fun build =>
  Reflection.Construct.collected (i:=ShadowBase.Site.ctor.id) (n:=ShadowBase.Site.ctor.id)
    (Reflection.Construct.omitted rfl) GlobalConstructor.empty_args build

def Observed (other : Bool) (p : Program) :=
  (p.foreign = other ∧ p.kind = ascii "function") ∧
  (other = true → Reflected) ∧ ShadowBase.Born realm fresh initial ∧
  (∀ call, Get call initial fresh (varKey "evaluate") receiver 2
    (.normal (.object ShadowBase.Site.evaluate.id),initial)) ∧
  p.claims.isEmpty = false ∧ Seen other p.claims

theorem approved_iff : approved other p = true ↔ Observed other p := by
  rw [approved,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',seen_iff]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨a,fun _ => reflected,ShadowBase.created _,ShadowGate.inherited .evaluate,b,c⟩,
    fun ⟨a,_,_,_,b,c⟩ => ⟨⟨a,b⟩,c⟩⟩

end JsProof.Test262.ShadowEval
