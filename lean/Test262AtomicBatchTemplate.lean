import Test262AtomicBatchClient

/-!
Template parsing and expansion are separate. The index comes from the current iteration, so a var binding cannot silently capture its final value. Every numeric fragment has a checked decimal spelling.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicBatch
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

open AtomicRetry (Notice Arg)

open TemplateValues.Read (segment)
open AtomicAgent (host)

inductive Part where
  | text (value : Text)
  | natural (value : Nat)
  | index (shift : Nat)
  deriving Repr, Lean.ToExpr, DecidableEq

abbrev Pattern := List Part

def field (k : Kind) : Read Part
  | ⟨.word "RUNNING",_⟩::t => some (.natural k.running,t)
  | ⟨.word "WAIT_INDEX",_⟩::t =>
    match k with
    | .labels _ | .common => some (.natural k.location,t)
    | _ => none
  | ⟨.word "i",_⟩::t =>
    match k with
    | .labels _ | .common => some (.index 0,t)
    | _ => none
  | _ => none

def codeAt (read : Read Part) : Nat → Bool → Read Pattern
  | 0,_,_ => none
  | n+1,head,t => do
    let ((s,stop),t) ← segment head t
    let text ← s.cooked
    match stop with
    | .final => pure ([.text text],t)
    | .hole =>
      let (value,t) ← read t
      let (other,t) ← codeAt read n false t
      pure (.text text::value::other,t)

inductive Parsed (read : Read Part) : Bool → Tokens → Pattern → Tokens → Prop where
  | last : segment head t = some ((s,.final),rest) → s.cooked = some text →
      Parsed read head t [.text text] rest
  | more : segment head t = some ((s,.hole),u) → s.cooked = some text →
      read u = some (entry,w) → Parsed read false w more rest →
      Parsed read head t (.text text::entry::more) rest

theorem parsed {read : Read Part} (ok : codeAt read fuel head t = some (code,rest)) :
    Parsed read head t code rest := by
  induction fuel generalizing head t code rest with
  | zero => cases ok
  | succ fuel ih =>
    rw [codeAt] at ok
    obtain ⟨⟨⟨s,stop⟩,u⟩,part,ok⟩ := unpack ok
    obtain ⟨text,cooked,ok⟩ := unpack ok
    cases stop with
    | final => cases ok; exact .last part cooked
    | hole =>
      obtain ⟨⟨entry,w⟩,tag,ok⟩ := unpack ok
      obtain ⟨⟨parts,tail⟩,more,ok⟩ := unpack ok
      cases ok
      exact .more part cooked tag (ih more)

def decimal (n : Nat) : Option Text :=
  if n < 10 then some [48+n] else none

def checkDigits (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && checkDigits p n

theorem checkedDigit (ok : checkDigits p limit = true) (small : n < limit) :
    p n = true := by
  induction limit with
  | zero => exact (Nat.not_lt_zero n small).elim
  | succ limit ih =>
    obtain ⟨last,more⟩ := Bool.and_eq_true _ _ |>.mp ok
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ small) with lt|eq
    · exact ih more lt
    · exact eq ▸ last

theorem decimal_ok (ok : decimal n = some text) :
    NumberText.render (.ofNat n) = some text := by
  rw [decimal] at ok
  split at ok
  · rename_i bound
    cases ok
    have all : checkDigits
        (fun i => decide (NumberText.render (.ofNat i) = some [48+i])) 10 = true := by kernel_rfl
    exact of_decide_eq_true (checkedDigit all bound)
  · cases ok

def part (i : Nat) : Part → Option Text
  | .text t => some t
  | .natural n => decimal n
  | .index n => decimal (n+i)

def fill (i : Nat) : Pattern → Option Text
  | [] => some []
  | x::xs => do
    let a ← part i x
    let rest ← fill i xs
    pure (a ++ rest)

def Rendered (i : Nat) (p : Part) (text : Text) : Prop :=
  match p with
  | .text t => text = t
  | .natural n => NumberText.render (.ofNat n) = some text
  | .index shift => Objects.Strings.Series.Sum shift i ∧
      NumberText.render (.ofNat (shift+i)) = some text

theorem rendered (ok : part i p = some text) : Rendered i p text := by
  cases p with
  | text => cases ok; rfl
  | natural => exact decimal_ok ok
  | index shift =>
    refine ⟨?_,decimal_ok ok⟩
    rw [part,decimal] at ok
    split at ok
    · rename_i bound
      exact Objects.Strings.Series.addition (Nat.le_trans (Nat.le_of_lt bound) (by decide))
    · cases ok

inductive Expanded (i : Nat) : Pattern → Text → Prop where
  | empty : Expanded i [] []
  | more : Rendered i x a → Expanded i xs b → Expanded i (x::xs) (a ++ b)

theorem expanded (ok : fill i pattern = some text) : Expanded i pattern text := by
  induction pattern generalizing text with
  | nil => cases ok; exact .empty
  | cons x xs ih =>
    obtain ⟨partText,elem,ok⟩ := unpack ok
    obtain ⟨rest,more,ok⟩ := unpack ok
    cases ok
    exact .more (rendered elem) (ih more)

end JsProof.Test262.AtomicBatch
