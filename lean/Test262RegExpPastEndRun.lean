import Test262RegExpPastEndLoop

/-! A proof rule for sufficiently large cursors. Inputs at or below the
end of the subject require a different rule. Failing this check alone
does not refute the assertions. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpPastEnd
open Objects
open Values (Text Number)
open StringScripts (World State getter)
open RegExpExec (execKey lastKey)
open RegExpCore (Code)
open RegExpTemplate (text)
open ArraySearch (toLength truncate)
open Objects.Compound.Power (Engine Inputs ExactAt)

structure Program where
  data : Diagnostics
  indices : List Index
  deriving Repr, Lean.ToExpr

def checked (d : Diagnostics) (ns : List Number) :=
  d.ok && (decide (ns.length ≤ Arrays.maxLength) && ns.all (suitable d.subject))

def check (p : Program) :=
  match values power p.indices with
  | none => false
  | some ns => checked p.data ns

structure Verified (p : Program) : Prop where
  literals : ∃ a b, Created .g initial a ∧ Created .y a b ∧ Created .gy b base
  powerInput : Inputs 2 32
  complete : ∃ ns, (∀ engine : Engine, ExactAt engine 2 32 →
      Evaluated (engine (.ofNat 2) (.ofNat 32)) p.indices ns) ∧
    Safe p.data ∧ Arrays.literal (some 1) (cells ns) = some (table ns) ∧
    base.node address = none ∧ base.allocate (table ns) = (address,world ns) ∧
    Steps p.data ns 0 ns (world ns) (world ns)

theorem verified (hit : check p = true) : Verified p := by
  unfold check at hit
  cases counted : values power p.indices with
  | none => rw [counted] at hit;cases hit
  | some ns =>
    rw [counted] at hit
    obtain ⟨valid,ok⟩ := Bool.and_eq_true_iff.mp hit
    obtain ⟨length,all⟩ := Bool.and_eq_true_iff.mp ok
    have small := of_decide_eq_true length
    have existsArray := built small
    exact ⟨fresh,operands,ns,fun _ h => actual counted h,safe valid,
      existsArray.1,existsArray.2.1,existsArray.2.2.1,
      steps small (safe valid) all rfl (Nat.zero_add _)⟩

theorem assemble {p : Program}
    (built : values power p.indices = some ns) (valid : p.data.ok = true)
    (size : decide (ns.length ≤ Arrays.maxLength) = true)
    (entries : ns.all (suitable p.data.subject) = true) : check p = true := by
  rw [check,built]
  dsimp only [checked]
  rw [valid,size,entries]
  rfl

theorem extend {s : Text} {n : Number} {ns : List Number}
    (head : suitable s n = true) (tail : ns.all (suitable s) = true) :
    (n :: ns).all (suitable s) = true := by
  rw [List.all_cons,head,tail]
  rfl

end JsProof.Test262.RegExpPastEnd
