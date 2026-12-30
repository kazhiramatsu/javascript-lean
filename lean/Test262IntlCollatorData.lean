import Test262IntlCollatorDataRead
import Test262Reflexivity
import Test262Source

/-!
Finite collation assumptions are local to each data family. The
detached sort proof includes stability, indexed reads and writeback.
Both possible German search weightings have to verify.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCollatorData
open Values Objects


open Intl.CollatorData
inductive Kind where
  | latin | phone | usage
  deriving Lean.ToExpr, Repr, DecidableEq

def run (w : Weight) (t : Trial) := Intl.CollatorData.verify w t.input t.expected

def verify : Kind → Program → Bool
  | .latin,.basic t => run .latin t
  | .phone,.phone t => run .phone t
  | .usage,.usage x y => run .german x && run .phone y && run .secondary y
  | _,_ => false

def Good (w : Weight) (t : Trial) := Checked w t.input t.expected

structure German (x y : Trial) : Prop where
  normal : Good .german x
  tied : Good .phone y
  finer : Good .secondary y
  search : ∀ o, Conforms .phone y.input o ∨ Conforms .secondary y.input o →
    Tested o y.input y.expected

def Cases : Kind → Program → Prop
  | .latin,.basic t => Supported basic ∧ Good .latin t
  | .phone,.phone t =>
    Good .phone t ∧ ∀ x, Chosen x →
    (Found x 0 ∨ Found x 1) ∧ Intl.ResultField.Fresh "locale" (some (Intl.Compare.text x))
  | .usage,.usage x y => German x y
  | _,_ => False

def Passed (k : Kind) (p : Program) := Intl.CollatorSort.Cached ∧ Cases k p

theorem good {t : Trial} {w} (ok : run w t = true) : Good w t :=
  Intl.CollatorData.verified ok

theorem verified {profile p} (done : verify profile p = true) : Passed profile p := by
  refine ⟨Intl.CollatorSort.cached,?_⟩
  cases profile <;> cases p <;> try contradiction
  · exact ⟨basicSupported,good done⟩
  · exact ⟨good done,fun _ => active⟩
  · rw [verify,Bool.and_eq_true,Bool.and_eq_true] at done
    obtain ⟨⟨a,b⟩,c⟩ := done
    have tied := good b
    have finer := good c
    exact ⟨good a,tied,finer,
      fun o matchWeights => matchWeights.elim (tied.runs o) (finer.runs o)⟩


def Pass (profile : Kind) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed profile p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {profile : Kind}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify profile p = true) (mode : Bool) : Pass profile mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.IntlCollatorData
