import Test262LiteralMethod
import Test262NumberText
import Test262StringInteger

/-!
Decimal BigInt property names, ECMA-262 (2025) §§6.1.6.2.21, 7.1.17 and 12.9.3. The lexical path and the semantic path share a verified exact radix-ten label. Suffix and token boundaries are checked before the Script reader receives the numeric value. There is no binary64 conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralBigInt
open Values (Text Datum)
open Objects (Key ObjectId Heap Descriptor Object)
open GeneratorMeta (num str key ascii fn unpack repack)
open LiteralMethod (Closure Registry fresh retrieve Probe)

abbrev Tokens := Runtime.Tokens
abbrev V := Objects.Value

def nonempty : Text → Bool
  | [] => false
  | [48] => true
  | 48 :: _ => false
  | _ => true

def Canonical (n : Nat) (s : Text) :=
  nonempty s = true ∧ BigIntText.Digits 10 0 s n

def label (n : Nat) : Option Text :=
  let s := NumberText.digits n
  if nonempty s = true ∧ BigIntText.scan 10 0 0 s = some n then some s else none

theorem label_iff {n s} :
    label n = some s ↔ NumberText.digits n = s ∧ Canonical n s := by
  unfold label
  dsimp only
  constructor
  · intro ok
    split at ok
    next yes => cases ok; exact ⟨rfl,yes.1,BigIntText.scanned.mp yes.2⟩
    next => cases ok
  · rintro ⟨rfl,valid,read⟩
    exact ite_eq_left ⟨valid,BigIntText.scanned.mpr read⟩

theorem injective {a b s} (left : label a = some s) (right : label b = some s) : a = b :=
  BigIntText.digits_unique (label_iff.mp left).2.2 (label_iff.mp right).2.2

theorem separated {a b s} (ne : a ≠ b) (left : label a = some s) : label b ≠ some s :=
  fun right => ne (injective left right)

namespace Lex

abbrev Input := Runtime.Input
abbrev Part := Runtime.Lex.Part

def splitDigits : Input → Text × Input
  | [] => ([],[])
  | c::cs =>
    if digit c then
      let (digits,tail) := splitDigits cs
      (c.toNat::digits,tail)
    else ([],c::cs)

def finish (s : Text) : Input → Option (Nat × Input)
  | 'n'::tail => do
    guard (!tail.head?.any idPart)
    let n ← BigIntText.scan 10 0 0 s
    if label n = some s then pure (n,tail) else none
  | _ => none

theorem exactValue {n s cs tail} (ok : finish s cs = some (n,tail)) :
    cs = 'n'::tail ∧ tail.head?.any idPart = false ∧ Canonical n s ∧ label n = some s := by
  unfold finish at ok
  split at ok
  next rest =>
    obtain ⟨_,boundary,ok⟩ := unpack ok
    obtain ⟨m,_,ok⟩ := unpack ok
    split at ok
    next matched =>
      cases ok
      refine ⟨rfl,?_,(label_iff.mp matched).2,matched⟩
      have b := GeneratorMeta.guarded boundary
      cases val : tail.head?.any idPart <;> first | rfl | rw [val] at b; cases b
    next => cases ok
  next => cases ok

-- Numeric tokens in this profile are exclusively BigInt. The general
-- scanner is invoked only for non-digits and cannot emit a second kind
-- of numeric token even if it acquires additional numeric forms later.
def read (line : Bool) (c : Char) (cs : Input) : Option (Part × Input) := do
  if digit c then
    let (ds,rest) := splitDigits cs
    let (n,tail) ← finish (c.toNat::ds) rest
    pure (.symbol (.number n),tail)
  else
    let (p,tail) ← Runtime.Lex.read false line c cs
    match p with
    | .symbol (.number _) | .symbol (.tenths ..) => none
    | _ => some (p,tail)

def scan : Nat → Bool → Input → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | fuel+1,line,c::cs => do
    let (p,rest) ← read line c cs
    pure (p.emit line (← scan fuel p.after rest))

end Lex

def lex (src : String) : Result Tokens :=
  let input := bytes src
  if input.contains '\\' then reject "unsupported-token" "bigint key escapes"
  else match Lex.scan (src.utf8ByteSize+1) true input with
  | none => reject "unsupported-token" "bigint key"
  | some ts => .ok ts

end JsProof.Test262.LiteralBigInt
