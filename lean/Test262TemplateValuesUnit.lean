import Test262ChainCallTemplate
import Test262ArrowBindings
import Test262EvalResultTransfer

/-!
ECMA-262 16th edition §§12.9.6.1–2. Interpret Template Value (TV) and
Template Raw Value (TRV) in UTF-16. Preserve lone surrogates written as
escapes and normalize line terminators before concatenation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateValues
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open Objects.Assign (indexKey lengthKey)
open Objects.Integrity (protect protect_holds Holds)

abbrev Input := List Char

structure Segment where
  cooked : Option Text
  raw : Text
  deriving Repr, DecidableEq, Lean.ToExpr

def Segment.empty : Segment := ⟨some [],[]⟩

def Segment.append (a b : Segment) : Segment :=
  ⟨(do pure ((← a.cooked) ++ (← b.cooked))),a.raw ++ b.raw⟩

def Segment.valid (s : Segment) :=
  s.raw.all (fun n => n < 65536) &&
  (s.cooked.getD []).all (fun n => n < 65536)

def Segment.Valid (s : Segment) := Text.Valid s.raw ∧ ∀ c, s.cooked = some c → Text.Valid c

theorem valid_text {s : Text} (h : s.all (fun n => n < 65536) = true) : Text.Valid s := by
  intro u member
  induction member with
  | head _ =>
    rw [List.all_cons] at h
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  | tail _ _ ih =>
    rw [List.all_cons] at h
    exact ih (Bool.and_eq_true_iff.mp h).2

theorem segment_valid {s : Segment} (h : s.valid = true) : s.Valid := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨valid_text a,?_⟩
  intro text cooked
  rw [cooked] at b
  exact valid_text b

theorem append_valid {a b : Segment} (x : a.Valid) (y : b.Valid) : (a.append b).Valid := by
  refine ⟨Text.valid_append.mpr ⟨x.1,y.1⟩,?_⟩
  intro text cooked
  obtain ⟨u,left,ok⟩ := unpack cooked
  obtain ⟨v,right,ok⟩ := unpack ok
  cases ok
  exact Text.valid_append.mpr ⟨x.2 _ left,y.2 _ right⟩

theorem invalid_left {a : Segment} (bad : a.cooked = none) (b) :
    (a.append b).cooked = none := by
  dsimp only [Segment.append]
  rw [bad]; rfl

theorem invalid_right {b : Segment} (bad : b.cooked = none) (a : Segment) :
    (a.append b).cooked = none := by
  dsimp only [Segment.append]
  cases a.cooked <;> rw [bad] <;> rfl

def Segment.value (s : Segment) : V :=
  match s.cooked with
  | none => .undef
  | some text => .primitive (.text text)

def Segment.spelling (s : Segment) : V := .primitive (.text s.raw)

/-- Width counts source bytes after the initial backslash. Line
continuations discard their cooked text. CR and CRLF both contribute a
single LF to the raw value, whereas LS and PS retain their code points. -/
def rawEscape (xs : Input) (n : Nat) : Option Text := do
  let c::cs := xs | none
  if c = '\r' then return [92,10]
  if c.toNat < 128 then return 92 :: (xs.take n).map Char.toNat
  let (part,k) ← Text.chunk c cs
  guard (k+1 = n)
  pure (92::part)

def invalidStart : Input → Bool
  | [] => false
  | c::_ => c == 'x' || c == 'u' || digit c

/-- For an invalid escape, retain the slash and resume scanning the
unchanged tail. Any consumed prefix of a NotEscapeSequence consists only
of ASCII letters, decimal/hex digits and braces, so it introduces no raw
escape or substitution boundary. The cooked value is already undefined. -/
def character (c : Char) (xs : Input) : Option (Segment × Nat) := do
  if c = '\r' then return (⟨some [10],[10]⟩,if xs.head? = some '\n' then 1 else 0)
  if c = '\n' then return (⟨some [10],[10]⟩,0)
  match Text.chunk c xs with
  | some (cooked,k) =>
    if c = '\\' then pure (⟨some cooked,← rawEscape xs k⟩,k)
    else pure (⟨some cooked,cooked⟩,k)
  | none =>
    guard (c = '\\' ∧ invalidStart xs = true)
    pure (⟨none,[92]⟩,0)

theorem bad_escape {xs} (invalid : Text.chunk '\\' xs = none) (start : invalidStart xs = true) :
    character '\\' xs = some (⟨none,[92]⟩,0) := by
  rw [character,ite_eq_right (by decide),ite_eq_right (by decide),invalid]
  exact repack (permit ⟨rfl,start⟩) rfl

theorem line_ends (rest : Input) :
    character '\r' ('\n'::rest) = some (⟨some [10],[10]⟩,1) ∧
    character '\n' rest = some (⟨some [10],[10]⟩,0) ∧
    character '\\' ('\r'::'\n'::rest) = some (⟨some [],[92,10]⟩,2) :=
  ⟨rfl,rfl,rfl⟩

theorem line_continuation (rest : Input) :
    character '\\' ('\n'::rest) = some (⟨some [],[92,10]⟩,1) ∧
    character '\\' (bytes "\u2028" ++ rest) = some (⟨some [],[92,0x2028]⟩,3) ∧
    character '\\' (bytes "\u2029" ++ rest) = some (⟨some [],[92,0x2029]⟩,3) :=
  ⟨rfl,rfl,rfl⟩

end JsProof.Test262.TemplateValues
