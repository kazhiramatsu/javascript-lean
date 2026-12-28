import ObjectRegExpSpaceTable
import Test262RegExpScan

/-!
ES2025 §§12.2–12.3. Reuse validated UTF-8 decoding only for unescaped scalars. Raw CR and LF are admitted explicitly here. Backslash escapes cannot introduce whitespace outside string literals.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralSpace
open Values (Text)
open Objects.RegExpSpaceTable (canonical listed)
open Objects.Assign (bind_some_iff)

abbrev Input := List Char

/-- LineTerminator and WhiteSpace have different roles for the syntactic grammar. -/
def isLine (n : Nat) : Bool := n == 10 || n == 13 || n == 8232 || n == 8233

theorem line_iff (n) : isLine n = true ↔ n = 10 ∨ n = 13 ∨ n = 8232 ∨ n = 8233 := by
  simp only [isLine,Bool.or_eq_true]
  constructor
  · rintro (((h | h) | h) | h)
    · exact .inl (Nat.eq_of_beq_eq_true h)
    · exact .inr (.inl (Nat.eq_of_beq_eq_true h))
    · exact .inr (.inr (.inl (Nat.eq_of_beq_eq_true h)))
    · exact .inr (.inr (.inr (Nat.eq_of_beq_eq_true h)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact .inl (.inl (.inl rfl))
    · exact .inl (.inl (.inr rfl))
    · exact .inl (.inr rfl)
    · exact .inr rfl

def raw (c : Char) (xs : Input) : Option (Nat × Nat) :=
  if c == '\\' then none
  else if c == '\n' || c == '\r' then some (c.toNat,0)
  else do
    let ([n],extra) ← Text.chunk c xs | none
    pure (n,extra)

def step : Input → Option (Nat × Input)
  | [] => none
  | c :: xs => do
    let (n,extra) ← raw c xs
    if NumericText.space n then some (n,xs.drop extra) else none

theorem consumed {cs n tail} (ok : step cs = some (n,tail)) :
    n ∈ canonical ∧ tail.length < cs.length := by
  cases cs with
  | nil => cases ok
  | cons c xs =>
    obtain ⟨⟨k,w⟩,_,r⟩ := bind_some_iff.mp ok
    change (if NumericText.space k then some (k,xs.drop w) else none) = _ at r
    split at r
    next yes =>
      cases r
      exact ⟨(listed _).mp yes,Nat.lt_succ_of_le (by rw [List.length_drop]; exact Nat.sub_le ..)⟩
    next => cases r

def gap : Nat → Input → Option (Text × Input)
  | 0,_ => none
  | n+1,cs =>
    match step cs with
    | none => some ([],cs)
    | some (u,xs) => do
      let (vs,tail) ← gap n xs
      pure (u::vs,tail)

inductive Gap : Input → Text → Input → Prop
  | stop : step cs = none → Gap cs [] cs
  | more : step cs = some (u,xs) → Gap xs us tail → Gap cs (u::us) tail

theorem sound {fuel cs us tail} (ok : gap fuel cs = some (us,tail)) : Gap cs us tail := by
  induction fuel generalizing cs us tail with
  | zero => cases ok
  | succ n ih =>
    cases taken : step cs with
    | none => rw [gap,taken] at ok; cases ok; exact .stop taken
    | some pair =>
      obtain ⟨u,xs⟩ := pair
      rw [gap,taken] at ok
      obtain ⟨⟨vs,q⟩,seen,h⟩ := bind_some_iff.mp ok
      cases h
      exact .more taken (ih seen)

theorem complete {fuel cs us tail} (seen : Gap cs us tail) (enough : cs.length < fuel) :
    gap fuel cs = some (us,tail) := by
  induction seen generalizing fuel with
  | stop endOfGap =>
    cases fuel with
    | zero => exact nomatch Nat.not_lt_zero _ enough
    | succ n => rw [gap,endOfGap]
  | more take _ ih =>
    cases fuel with
    | zero => exact nomatch Nat.not_lt_zero _ enough
    | succ n =>
      have rest := ih (Nat.lt_of_lt_of_le (consumed take).2 (Nat.le_of_lt_succ enough))
      rw [gap,take]
      exact bind_some_iff.mpr ⟨_,rest,rfl⟩

def readGap (cs : Input) := gap (cs.length+1) cs

theorem gap_iff : readGap cs = some (us,tail) ↔ Gap cs us tail :=
  ⟨sound,fun ok => complete ok (Nat.lt_succ_self _)⟩

theorem Gap.named {cs us tail} (seen : Gap cs us tail) :
    (∀ n ∈ us, n ∈ canonical) ∧ step tail = none := by
  induction seen with
  | stop last => exact ⟨fun _ h => (by cases h),last⟩
  | more hit _ ih =>
    refine ⟨?_,ih.2⟩
    intro n mem
    cases mem with
    | head => exact (consumed hit).1
    | tail _ rest => exact ih.1 _ rest

theorem Gap.unique {cs xs ys a b}
    (x : Gap cs xs a) (y : Gap cs ys b) : xs = ys ∧ a = b :=
  Prod.mk.inj (Option.some.inj ((gap_iff.mpr x).symm.trans (gap_iff.mpr y)))

end JsProof.Test262.LiteralSpace
