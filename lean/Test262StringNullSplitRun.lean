import Test262StringNullHookInput
import Test262StringSplitOrder

/-! The null splitter falls through to the ordinary string path.
Each direct compareArray call observes a freshly formed dense array
and does not retain it. A zero limit still requires the last conversion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000

namespace JsProof.Test262.StringNullSplit
open Objects
open Values (Number Text)
open StringNullHook (text pattern ops heap)
open Strings.SplitOrder (Numeric event cap)
open StringSplitOrder (uint)

structure Action where
  subject : Text
  limit : Option Nat
  expected : List Text
  deriving Repr, Lean.ToExpr

structure Program where
  query : Text
  actions : List Action
  deriving Repr, Lean.ToExpr

def size : Option Nat → Objects.Value
  | none => .undef
  | some n => .primitive (.number (.ofNat n))

def safe : Option Nat → Bool
  | none => true
  | some n => decide (n ≤ 2^53)

def base := heap .split none
def library (q : Text) := (ops q none).strings

theorem numeric (q : Text) (n : Option Nat) :
    Numeric (library q) base (size n) (n.map Number.ofNat) base := by
  cases n with
  | none => exact .default
  | some => exact .given (by intro bad;cases bad) rfl

theorem exactLimit {n : Option Nat} (ok : safe n = true) :
    cap uint (n.map Number.ofNat) = Strings.Splitting.limit n := by
  cases n with
  | none => rfl
  | some k =>
    have small : k ≤ 2^53 := of_decide_eq_true ok
    change StringSplit.modulo (ArraySearch.truncate (Number.ofNat k)) = _
    rw [ArraySearch.trunc_nat small]
    rfl

def Action.log (q : Text) (a : Action) : Strings.Trace StringScripts.State :=
  ⟨.normal (.text q),base,.text (text a.subject) (.normal a.subject) ::
    (event (size a.limit) (a.limit.map Number.ofNat) ++ [.text pattern (.normal q)])⟩

def Action.check (q : Text) (a : Action) :=
  Strings.allowed a.subject && safe a.limit &&
  decide (Strings.Splitting.split a.subject (some q) (Strings.Splitting.limit a.limit) =
    a.expected) && (Arrays.literal (some 1) (StringSplit.slots a.expected)).isSome

structure Valid (q : Text) (a : Action) : Prop where
  lookup : ∀ ed, Strings.Protocol.Executed ed (ops q none)
    (StringNullHook.request .split a.subject (size a.limit)) base (.normal none,base)
  conversions : Strings.SplitOrder.Executed uint (library q) base (text a.subject)
    pattern (size a.limit) (a.log q) (.normal a.expected)
  cuts : Strings.Splitting.Split a.subject (some q) (Strings.Splitting.limit a.limit) a.expected
  array : ∃ o, Arrays.literal (some 1) (StringSplit.slots a.expected) = some o ∧
    StringSplit.Dense o a.expected

theorem action {a : Action} (query : Strings.allowed q = true) (ok : a.check q = true) :
    Valid q a := by
  rw [Action.check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨small,bounded⟩,eq⟩,created⟩ := ok
  have split := Strings.Splitting.split_iff.mp (of_decide_eq_true eq)
  have receiver := Strings.MatchCreation.primitive small (library q) base
  have sep := Strings.coerce_iff.mpr (StringNullHook.converted .split none query)
  refine ⟨StringNullHook.absent .split a.subject q none (size a.limit),?_,split,?_⟩
  · have plan : Strings.Executes (library q) base
        (Strings.SplitOrder.plan (text a.subject) pattern (size a.limit)) (a.log q) :=
      Strings.run_iff.mp (Strings.SplitOrder.normal_iff.mpr
        ⟨_,_,_,_,_,receiver,numeric q a.limit,sep,rfl,rfl⟩)
    refine ⟨plan,Strings.effects plan,?_⟩
    refine ⟨_,_,_,_,_,_,receiver,numeric q a.limit,sep,rfl,rfl,?_,rfl⟩
    rw [exactLimit bounded]
    exact split
  · cases hit : Arrays.literal (some 1) (StringSplit.slots a.expected) with
    | none => rw [hit] at created; cases created
    | some o => exact ⟨o,rfl,StringSplit.dense hit⟩

def check (p : Program) :=
  Strings.allowed p.query && !p.actions.isEmpty && p.actions.all (Action.check p.query)

def Verified (p : Program) :=
  StringEdition.Listed .split ∧ StringNullHook.Installed .split ∧ p.actions ≠ [] ∧
    ∀ a ∈ p.actions, Valid p.query a

theorem verified (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at ok
  refine ⟨StringEdition.listed _,StringNullHook.installed _,?_,fun a member =>
    action ok.1.1 (StringNullHook.each ok.2 a member)⟩
  intro bad
  rw [bad] at ok
  cases ok.1.2

end JsProof.Test262.StringNullSplit
