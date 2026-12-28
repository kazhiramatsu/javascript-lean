import ObjectRegExpPointClass
import Test262RegExpDelimiter

/-! Whole-token parsing of Unicode atom escapes and single-interval
classes. The class is compiled to the image proven in
ObjectRegExpPointClass, so no second case conversion is enabled. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpPoint
open Objects.RegExpPoint (Pair pair single)
open Objects.RegExpCore (Class)
open Objects.Assign (bind_some_iff)
open RegExpDelimiterScan (splitBody exact_split)
open RegExpSyntax (Chars Literal Reader)
open RegExpContext.Syntax (flags)

def endpoint (inClass : Bool) : Reader Nat
  | '\\' :: 'b' :: ts => if inClass then some (8,ts) else none
  | '\\' :: 'u' :: a :: b :: c :: d :: ts => do
    guard (a ≠ '{')
    let ([x],5) ← Values.Text.chunk '\\' ['u',a,b,c,d] | none
    return (x,ts)
  | '\\' :: c :: ts => do
    guard ((bytes "^$\\.*+?()[]{}|/").contains c || (inClass && c == '-'))
    return (c.toNat,ts)
  | c :: ts => do
    guard (inClass && !(bytes "\\[]^-").contains c)
    return (c.toNat,ts)
  | _ => none

def endpoints : Chars → Option (Nat × Nat)
  | '[' :: ts => do
    let (lo,tail) ← endpoint true ts
    match tail with
    | [']'] => return (lo,lo)
    | '-' :: rest => do
      let (hi,[']']) ← endpoint true rest | none
      guard (lo ≤ hi)
      return (lo,hi)
    | _ => none
  | ts => do
    let (x,[]) ← endpoint false ts | none
    return (x,x)

def select (fold : Bool) (lo hi : Nat) : Option Class :=
  if fold then
    if lo = hi then (pair lo).map Pair.members else none
  else some (single lo hi)

theorem selected (ok : select fold lo hi = some p) :
    (fold = false ∧ p = single lo hi) ∨
    (fold = true ∧ lo = hi ∧ ∃ a, pair lo = some a ∧ p = a.members) := by
  rw [select] at ok
  split at ok
  next active =>
    split at ok
    next singleton =>
      cases found : pair lo with
      | none => rw [found] at ok;cases ok
      | some a =>
        rw [found] at ok
        cases ok
        exact Or.inr ⟨active,singleton,a,rfl,rfl⟩
    next => cases ok
  next off => cases ok;exact Or.inl ⟨Bool.eq_false_iff.mpr off,rfl⟩

def literal (name : String) : Option Literal := do
  let '/' :: xs := bytes name | none
  let (cs,fs) ← splitBody xs
  if flags (bytes "guimy") fs && fs.contains 'u' then
    let (lo,hi) ← endpoints cs
    let cls ← select (fs.contains 'i') lo hi
    return ⟨⟨.one cls,0,fs.contains 'g',fs.contains 'y',false⟩,fs.map Char.toNat⟩
  else none

theorem decoded (ok : literal name = some p) :
    ∃ cs fs lo hi cls, bytes name = '/' :: cs ++ '/' :: fs ∧
      flags (bytes "guimy") fs = true ∧ fs.contains 'u' = true ∧
      endpoints cs = some (lo,hi) ∧ select (fs.contains 'i') lo hi = some cls ∧
      p = ⟨⟨.one cls,0,fs.contains 'g',fs.contains 'y',false⟩,fs.map Char.toNat⟩ := by
  unfold literal at ok
  split at ok
  next seen =>
    obtain ⟨⟨cs,fs⟩,read,rest⟩ := bind_some_iff.mp ok
    dsimp only at rest
    split at rest
    next yes =>
      obtain ⟨⟨lo,hi⟩,range,rest⟩ := bind_some_iff.mp rest
      obtain ⟨cls,mode,done⟩ := bind_some_iff.mp rest
      cases done
      obtain ⟨flagsOK,full⟩ := Bool.and_eq_true_iff.mp yes
      refine ⟨cs,fs,lo,hi,cls,?_,flagsOK,full,range,mode,rfl⟩
      rw [seen,exact_split read];rfl
    next => cases rest
  next => cases ok

theorem class_only (tail : Chars) :
    endpoint true ('\\' :: 'b' :: tail) = some (8,tail) ∧
    endpoint false ('\\' :: 'b' :: tail) = none ∧
    endpoint false ('\\' :: '-' :: tail) = none := ⟨rfl,rfl,rfl⟩

end JsProof.Test262.RegExpPoint
