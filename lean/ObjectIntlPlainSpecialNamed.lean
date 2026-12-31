import ObjectIntlPlainSpecialRegex
import ObjectIntlPlainNumberCall

/-!
Three special values use the English NaN and infinity symbols and
the same cached getter as finite default-format numbers. The regular
expression check is independent of the text chosen for these symbols.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.PlainSpecial
open Values (Number Text)
open PlainNumber
open Scan (Branch)
inductive Named where
  | nan | infinity | minus
  deriving Repr, Lean.ToExpr, DecidableEq

def Named.argument : Named → Sign.Operand
  | .nan => .nan
  | .infinity => .infinity false
  | .minus => .infinity true

def Named.number (z : Named) := z.argument.number
def Named.spelling (z : Named) := Sign.format (Sign.profile .en) .plain .auto z.argument

def state := bindAt 10 (single .usual)
def namedInvoke (w : Frame) (f : Nat) (z : Named) : Option Text := do
  let some (.number,i) := w.heap.extra.captures f | none
  let some .usual := w.plans i | none
  return z.spelling

structure Initialized : Prop where
  make : Construct .usual 5 10 (initial .usual .usual) (single .usual)
  on : CallsOn .usual 10 11 (single .usual) state
  repeated : Access 10 11 state state
  invoke : ∀ z, namedInvoke state 11 z = some z.spelling
  nan : Named.nan.number = .nan
  plus : Named.infinity.number = .posInfinity
  minus : Named.minus.number = Number.posInfinity.negate

theorem initialized : Initialized :=
  ⟨(one _).1,(one _).2,(one _).2.again,fun _ => rfl,rfl,rfl,rfl⟩

def checkBranches (raw : Text) (bs : List Branch) :=
  (!bs.isEmpty) && bs.all Branch.valid && decide (Scan.code bs = raw) &&
  Scan.absent bs Named.nan.spelling && Scan.absent bs Named.infinity.spelling &&
  Scan.absent bs Named.minus.spelling

def check (raw : Text) : Bool := (Scan.parse raw).any (checkBranches raw)

structure Verified (raw : Text) : Prop where
  getter : Initialized
  unique : ∀ x y : Named, x ≠ y → x.spelling ≠ y.spelling
  language : ∃ bs, bs.isEmpty = false ∧ (∀ b ∈ bs, Branch.valid b = true) ∧
    Scan.code bs = raw ∧ ∀ z : Named, ¬ Scan.Match bs z.spelling

theorem verified {raw} (ok : check raw = true) : Verified raw := by
  cases compiled : Scan.parse raw with
  | none => rw [check,compiled] at ok; contradiction
  | some bs =>
    rw [check,compiled] at ok
    change checkBranches raw bs = true at ok
    simp only [checkBranches,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨nonempty,valid⟩,spelled⟩,a⟩,b⟩,c⟩ := ok
    refine ⟨initialized,?_,⟨bs,nonempty,(Values.checked_all _ _).mp valid,spelled,?_⟩⟩
    · intro x y
      cases x <;> cases y <;> decide
    · intro z
      cases z with
      | nan => exact Scan.excludes a
      | infinity => exact Scan.excludes b
      | minus => exact Scan.excludes c

end JsProof.Objects.Intl.PlainSpecial
