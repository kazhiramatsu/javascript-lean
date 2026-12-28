import ObjectRegExpQuantifierError

/-! A positive witness of a particular RegExpInitialize failure.
Recognition is deliberately partial. Neither a failed parser nor
the absence of a supported matcher is evidence of SyntaxError. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpFault
open Values (Text)
open Test262.RegExpSyntax (Chars)
open Test262.Negative.RegExp (Claim Permitted flagsOK)

def ascii (s : Text) :=
  let cs := s.map Char.ofNat
  if cs.map Char.toNat = s ∧ cs.all (fun c => c.toNat < 128) then some cs else none

theorem exact_input (ok : ascii s = some xs) :
    xs.map Char.toNat = s ∧ xs.all (fun c => c.toNat < 128) = true := by
  unfold ascii at ok
  dsimp only at ok
  split at ok
  next valid => cases ok;exact valid
  next => cases ok

inductive Dangling : Chars → Prop where
  | last : Dangling ['\\']
  | pair : Dangling xs → Dangling ('\\' :: c :: xs)
  | plain : c ≠ '\\' → Dangling xs → Dangling (c :: xs)

def dangling : Chars → Bool
  | [] => false
  | ['\\'] => true
  | '\\' :: _ :: xs => dangling xs
  | _ :: xs => dangling xs

theorem trailing (ok : dangling xs = true) : Dangling xs := by
  induction xs using dangling.induct with
  | case1 => cases ok
  | case2 => exact .last
  | case3 _ _ ih => exact .pair (ih ok)
  | case4 c xs single more ih =>
    have ne : c ≠ '\\' := by
      intro eq;subst c
      cases xs with
      | nil => exact single rfl rfl
      | cons => exact more _ _ rfl rfl
    rw [dangling.eq_4 c xs single more] at ok
    exact .plain ne (ih ok)

inductive Violation : Chars → Chars → Claim → Prop where
  | flags : flagsOK fs = false → Violation xs fs (.flags fs)
  | escape : Dangling xs → Violation xs fs .unclosed
  | quantifier : QuantifierError xs c → Violation xs fs c
  | interval : fs.contains 'u' = false → fs.contains 'v' = false →
      classBody xs = some ps → BadRange ps a b → Violation xs fs (.bounds a b)

def detect (xs fs : Chars) : Option Claim :=
  if flagsOK fs then
    if dangling xs then some .unclosed
    else
      match quantifyError xs with
      | some c => some c
      | none => do
        if fs.contains 'u' = false ∧ fs.contains 'v' = false then
          let ps ← classBody xs
          let (a,b) ← descending ps.length ps
          some (.bounds a b)
        else none
  else some (.flags fs)

theorem detected (ok : detect xs fs = some c) : Violation xs fs c := by
  unfold detect at ok
  split at ok
  · split at ok
    next bad => cases ok;exact .escape (trailing bad)
    next =>
      split at ok
      next q seen => cases ok;exact .quantifier (quantifier_error seen)
      next =>
        split at ok
        next modes =>
          obtain ⟨ps,tokens,rest⟩ := Assign.bind_some_iff.mp ok
          obtain ⟨⟨a,b⟩,bad,done⟩ := Assign.bind_some_iff.mp rest
          cases done
          exact .interval modes.1 modes.2 tokens (range_error bad)
        next => cases ok
  next invalid => cases ok;exact .flags (Bool.eq_false_iff.mpr invalid)

theorem Violation.impossible (bad : Violation xs fs c) (strict : Bool) :
    ¬ Permitted strict c := by
  cases bad with
  | flags no =>
    intro yes
    exact Bool.noConfusion (no.symm.trans yes.checked)
  | escape => intro yes;cases yes
  | quantifier failed => exact failed.impossible strict
  | interval _ _ _ range =>
    intro yes
    cases yes with
    | bounds le => exact Nat.not_lt_of_le le range.strict

def diagnose (s f : Text) := do detect (← ascii s) (← ascii f)

def Rejects (s f : Text) :=
  ∃ xs fs c, xs.map Char.toNat = s ∧ fs.map Char.toNat = f ∧ Violation xs fs c ∧
    ∀ strict, ¬ Permitted strict c

theorem rejected (ok : diagnose s f = some c) : Rejects s f := by
  obtain ⟨xs,first,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨fs,second,hit⟩ := Assign.bind_some_iff.mp rest
  exact ⟨xs,fs,c,(exact_input first).1,(exact_input second).1,detected hit,(detected hit).impossible⟩

end JsProof.Objects.RegExpFault
