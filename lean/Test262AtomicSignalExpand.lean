import Test262AtomicSignalGate
import Test262AsyncAtomicWokenLex

/-!
Template interpolation supports only the startup index and the selected pinned timeout. Each segment retains its cooked value and is followed by another segment or the exact worker terminator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicSignal
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicAgent (View)
open AtomicImmediate (inspected)
open AtomicNotify (Effect Waiter Count)
open AtomicWaitGate (Layout)

open AtomicAgent (Merge Ordered Together Limit Notice)
open AsyncAtomicWake (Sample Clock Measured)
open AsyncAtomicWoken (under timely)
open AsyncAtomicNotify (notifiedText)

open TemplateValues.Read (segment)

abbrev lex := AsyncAtomicWoken.lex

def delay (huge : Bool) := if huge then 10000 else 1000

def substText (huge : Bool) : String → Option Text
  | "RUNNING" => some (ascii "1")
  | "TIMEOUT" => some (ascii (if huge then "10000" else "1000"))
  | _ => none

theorem decimal (huge : Bool) :
    NumberText.render (.ofNat 1) = substText huge "RUNNING" ∧
    NumberText.render (.ofNat (delay huge)) = substText huge "TIMEOUT" :=
  ⟨AtomicAgent.substitutions.1,by cases huge <;> kernel_rfl⟩

def expand (huge : Bool) : Nat → Bool → Read Text
  | 0,_,_ => none
  | n+1,head,t => do
    let ((s,stop),tail) ← segment head t
    let chunk ← s.cooked
    match stop with
    | .final => pure (chunk,tail)
    | .hole =>
      let ⟨.word name,_⟩::tail := tail | none
      let value ← substText huge name
      let (more,rest) ← expand huge n false tail
      pure (chunk ++ (value ++ more),rest)

inductive Expanded (huge : Bool) : Bool → Tokens → Text → Tokens → Prop where
  | done : segment head t = some ((s,.final),rest) → s.cooked = some chunk →
      Expanded huge head t chunk rest
  | next : segment head t = some ((s,.hole),⟨.word name,line⟩::tail) →
      s.cooked = some chunk → substText huge name = some value →
      Expanded huge false tail more rest →
      Expanded huge head t (chunk ++ (value ++ more)) rest

theorem expanded (ok : expand huge fuel head t = some (code,rest)) :
    Expanded huge head t code rest := by
  induction fuel generalizing head t code rest with
  | zero => cases ok
  | succ fuel ih =>
    rw [expand] at ok
    obtain ⟨⟨⟨s,k⟩,tail⟩,step,ok⟩ := unpack ok
    obtain ⟨chunk,cooked,ok⟩ := unpack ok
    cases k with
    | final => cases ok; exact .done step cooked
    | hole =>
      dsimp only at ok
      split at ok
      next name line tail =>
        obtain ⟨value,bind,ok⟩ := unpack ok
        obtain ⟨⟨more,remaining⟩,nested,ok⟩ := unpack ok
        cases ok
        exact .next step cooked bind (ih nested)
      next => cases ok

end JsProof.Test262.AtomicSignal
