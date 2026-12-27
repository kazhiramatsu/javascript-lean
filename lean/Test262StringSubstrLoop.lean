import Test262StringSubstrGrid
import Test262StringAnnexSubstrRun

/-! All three dense-array iterations preserve order and duplicates.
A symbolic inner theorem covers every start/length combination without
unfolding every assertion in the kernel. The message interpolation is
part of argument evaluation even on a successful assertion. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringSubstrReference
open Objects
open Objects.Strings
open Objects.Strings.Substr.Reference
open Values (Text Number)
open StringSubstrGrid (Each Generated Valid)
open StringAnnexSubstr (entry table)
open StringScripts (World)

structure Message where
  left : Text
  middle : Text
  separator : Text
  right : Text
  deriving Lean.ToExpr

def short (s : Text) := allowed s && decide (s.length ≤ 256)
def Short (s : Text) := Text.Valid s ∧ s.length ≤ 256

theorem short_text (ok : short s = true) : Short s := by
  obtain ⟨valid,small⟩ := (Bool.and_eq_true ..).mp ok
  exact ⟨(allowed_iff.mp valid).1,of_decide_eq_true small⟩

def Message.safe (m : Message) :=
  short m.left && short m.middle && short m.separator && short m.right

def Message.fill (m : Message) (s a b : Text) :=
  m.left ++ s ++ m.middle ++ a ++ m.separator ++ b ++ m.right

theorem filled {m : Message} (guard : m.safe = true) (valid : Text.Representable s)
    (len : s.length ≤ limit) (aShort : Short a) (bShort : Short b) :
    Text.Representable (m.fill s a b) := by
  simp only [Message.safe,Bool.and_eq_true] at guard
  obtain ⟨⟨⟨l,c⟩,d⟩,r⟩ := guard
  have left := short_text l
  have center := short_text c
  have sep := short_text d
  have right := short_text r
  constructor
  · simp only [Message.fill,Text.valid_append]
    exact ⟨⟨⟨⟨⟨⟨left.1,valid.1⟩,center.1⟩,aShort.1⟩,sep.1⟩,bShort.1⟩,right.1⟩
  · simp only [Message.fill,List.length_append]
    have total := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add left.2 len) center.2) aShort.2) sep.2) bShort.2) right.2
    exact Nat.le_trans total (by decide)

def value : Option Number → Values.Datum
  | none => .undef
  | some x => .number x

def Admitted : Option Number → Prop
  | none => True
  | some x => Valid x

theorem rendered {arg : Option Number} (valid : Admitted arg) :
    ∃ s, StringScripts.codec.render (value arg) = some s ∧ Short s := by
  cases arg with
  | none => exact ⟨_,rfl,(allowed_iff.mp (by decide)).1,by decide⟩
  | some x =>
    obtain ⟨_,s,hit,good,low⟩ := valid
    exact ⟨s,hit,good.1,Nat.le_trans low (by decide)⟩

def NegativeSum (size : Nat) (a : Offset) :=
  ∀ n, a = .negative n →
    let z := (size : Int) - (↑(n+1) : Int)
    (Number.ofInt z).finiteUnits = some (decide (z < 0),z.natAbs*2^1074)

def Iteration (m : Message) (s : Text) (x : Number) (y : Option Number) :=
  NegativeSum s.length (integer x).1 ∧
  Checks s x y ∧
  (∀ h : World, ∃ actualLog referenceLog,
    Executes StringScripts.operations h (Substr.plan (target s) [num x,lengthArg y])
      ⟨.normal (.text (actual s x y)),h,actualLog⟩ ∧
    Executes StringScripts.operations h ((Position.span .substring).plan (target s)
      [num (low s x),num (high s x y)]) ⟨.normal (.text (expected s x y)),h,referenceLog⟩) ∧
  ∃ a b, StringScripts.codec.render (.number x) = some a ∧
    StringScripts.codec.render (value y) = some b ∧ Text.Representable (m.fill s a b) ∧
    Harness.same (.text (actual s x y)) (.text (expected s x y)) = true

theorem iteration {m : Message} (safe : m.safe = true) (good : Text.Representable s)
    (len : s.length ≤ limit) (vx : Valid x) (vy : Admitted y) : Iteration m s x y := by
  refine ⟨?_,checks _ _ _ len,?_,?_⟩
  · intro n eq
    rw [integer_index] at eq
    have bound := vx.1
    rw [eq] at bound
    exact exact_negative len bound
  · intro h
    obtain ⟨left,run⟩ := builtin StringScripts.operations h good x y
    obtain ⟨right,ref⟩ := baseline StringScripts.operations h good x y
    exact ⟨left,right,run,ref⟩
  · obtain ⟨a,left,l⟩ := rendered (arg := some x) vx
    obtain ⟨b,right,r⟩ := rendered vy
    exact ⟨a,b,left,right,filled safe good len l r,
      (Harness.same_iff _ _).mpr (congrArg Values.Datum.text (expected_eq _ _ _ len).symm)⟩

theorem with_undefined (valid : Each Valid numbers) :
    Each Admitted (numbers.map some ++ [none]) := by
  induction valid with
  | done => exact .cons True.intro .done
  | cons first _ ih => exact .cons first ih

structure Program where
  seeds : List Nat
  strings : List Text
  message : Message
  deriving Lean.ToExpr

def check (p : Program) :=
  !p.seeds.isEmpty && !p.strings.isEmpty &&
    decide (p.strings.length < 4294967296) &&
    p.seeds.all (fun n => decide (n ≤ limit)) &&
    p.strings.all StringSubstrGrid.eligible && p.message.safe &&
    match StringSubstrGrid.generate p.seeds with
    | none => false
    | some ns => decide (ns.length + 1 < 4294967296) && ns.all StringSubstrGrid.acceptable

def Verified (p : Program) :=
  p.seeds.isEmpty = false ∧ p.strings.isEmpty = false ∧
    p.strings.length < 4294967296 ∧ Each Exact p.seeds ∧
    ∃ ns, Generated p.seeds ns ∧ ns.length+1 < 4294967296 ∧ Each Valid ns ∧
      ∀ enabled : Bool, enabled = true → entry ∈ table enabled "String" ∧
        Each (fun s => Each (fun x => Each (Iteration p.message s x)
          (ns.map some ++ [none])) ns) p.strings

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  simp only [check,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,ds⟩,ss⟩,safe⟩,rest⟩ := ok
  refine ⟨a,b,c,Each.checked (fun n small => exact_small n (of_decide_eq_true small)) ds,?_⟩
  split at rest
  next => cases rest
  next ns hit =>
    obtain ⟨bound,all⟩ := (Bool.and_eq_true ..).mp rest
    have values := Each.checked StringSubstrGrid.accepted all
    have lengths := with_undefined values
    refine ⟨ns,StringSubstrGrid.generated hit,of_decide_eq_true bound,values,?_⟩
    rintro _ rfl
    refine ⟨(StringAnnexSubstr.table_at _).mpr rfl,?_⟩
    apply Each.checked _ ss
    intro s good
    obtain ⟨valid,len⟩ := StringSubstrGrid.eligible_text s good
    exact Each.mapProp values fun _ vx =>
      Each.mapProp lengths fun _ vy => iteration safe valid len vx vy

end JsProof.Test262.StringSubstrReference
