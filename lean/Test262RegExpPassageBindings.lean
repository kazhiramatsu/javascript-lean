import Test262RegExpPassageExec

/-! The loop writes the result variable even on its failing call.
The five Script cells are separate and each read or assignment is
valid in both strict and non-strict evaluation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpPassage
open Objects
open Values (Text)
open TopLevel (Env globalWrite)
open PrimitiveHome (key)
open RegExpSweep (Names Bound Registers Increment Written Read num text apart)

structure Vars where
  x : Names
  expected : String
  result : String
  deriving Lean.ToExpr

def Vars.y (a : Vars) := key a.expected
def Vars.z (a : Vars) := key a.result

structure Cells (a : Vars) (s : Text) (i target k : Nat) (e : Env) (v : Objects.Value) : Prop where
  regs : Registers a.x s i k e
  expected : Bound e a.y (num target)
  result : Bound e a.z v
  distinct : a.y ≠ a.z
  separate : apart a.y a.x
  apartResult : apart a.z a.x

structure Store (a : Vars) (e : Env) (v : Objects.Value) (f : Env) : Prop where
  saved : Written e a.z v f
  read : Read f a.z v

variable {a : Vars} {s : Text} {e : Env} {i target k : Nat} {v : Objects.Value}

theorem Cells.store (ready : Cells a s i target k e v) (w : Objects.Value) :
    ∃ f, Store a e w f ∧ Cells a s i target k f w := by
  obtain ⟨saved,atKey⟩ := ready.result.write w
  obtain ⟨sNe,rNe,kNe⟩ := ready.apartResult
  exact ⟨_,⟨saved,atKey.read⟩,
    ⟨ready.regs.separate,ready.regs.input.keep (Ne.symm sNe) w,
      ready.regs.receiver.keep (Ne.symm rNe) w,ready.regs.count.keep (Ne.symm kNe) w⟩,
    ready.expected.keep ready.distinct w,atKey,ready.distinct,ready.separate,ready.apartResult⟩

theorem Cells.next (ready : Cells a s i target k e v) (small : k+1 ≤ 2^53) :
    ∃ f, Increment a.x e f k ∧ Cells a s i target (k+1) f v := by
  obtain ⟨step,regs⟩ := ready.regs.increment small
  exact ⟨_,step,regs,ready.expected.keep ready.separate.2.2 _,
    ready.result.keep ready.apartResult.2.2 _,ready.distinct,ready.separate,ready.apartResult⟩

end JsProof.Test262.RegExpPassage
