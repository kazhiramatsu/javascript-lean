import ObjectRegExpNamedExec

/-! Non-Unicode global matching of either WhiteSpace or its
complement with a greedy positive repetition. Include line terminators
in the whitespace predicate. Work with single UTF-16 code units,
including surrogates, and arbitrary starting positions. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpSpaceClass
open Values (Text Number)
open RegExpCore (Class Code Hit initial Scanned)

def chars (inverted : Bool) : Class := ⟨[.space],inverted⟩
def accepts (inverted : Bool) (u : Nat) :=
  if inverted then !Test262.NumericText.space u else Test262.NumericText.space u

def program (inverted : Bool) : RegExpNames.Program :=
  ⟨.times 1 none true (.one (chars inverted)),[],true,false⟩

def spelling (inverted : Bool) : Text := [92,if inverted then 83 else 115,43]

def compile (s f : Text) : Option RegExpNames.Program :=
  if f = [103] then
    if s = spelling true then some (program true)
    else if s = spelling false then some (program false) else none
  else none

theorem compiled (b : Bool) : compile (spelling b) [103] = some (program b) := by
  cases b <;> rfl

theorem membership (b : Bool) (u : Nat) :
    (chars b).accepts false u = accepts b u := by
  change (if b then !((Test262.NumericText.space u || (false && Test262.NumericText.space (RegExpCore.alternate u))) || false)
    else ((Test262.NumericText.space u || (false && Test262.NumericText.space (RegExpCore.alternate u))) || false)) = _
  rw [Bool.false_and,Bool.or_false,Bool.or_false]
  rfl

def whole (i u : Nat) : Hit := ⟨initial i [u],initial (i+1) []⟩
def result (b : Bool) (i u : Nat) := if accepts b u then some (whole i u) else none

theorem entered (b : Bool) (i u : Nat) :
    (program b).code.attempt i [u] =
      if accepts b u then some (initial (i+1) []) else none := by
  rw [← membership]
  change (if (chars b).accepts false u then some (initial (i+1) []) else none) = _
  rfl

theorem scanned (b : Bool) (i u : Nat) :
    Scanned (program b).code i [u] (result b i u) := by
  rw [result]
  split
  next yes =>
    exact .found (by rw [entered,ite_eq_left yes])
  next no =>
    exact .retry (by rw [entered,ite_eq_right no]) rfl (.exhausted rfl)

theorem start (b : Bool) (n : Nat) (small : n ≤ ArraySearch.limit) :
    (program b).code.start (.ofNat n) = n := ArraySearch.length_nat small

theorem first (b : Bool) (u : Nat) :
    (program b).Found [u] (.ofNat 0) (result b 0 u) :=
  by
    have pos : (program b).code.start (.ofNat 0) = 0 := start b (n := 0) (by decide)
    rw [RegExpNames.Program.Found,show (program b).unicode = false from rfl]
    simp only [Bool.false_eq_true,ite_false]
    unfold Code.Selected
    dsimp only
    rw [pos]
    exact scanned b 0 u

theorem finished (b : Bool) (u : Nat) :
    (program b).Found [u] (.ofNat 1) none :=
  by
    have pos : (program b).code.start (.ofNat 1) = 1 := start b (n := 1) (by decide)
    rw [RegExpNames.Program.Found,show (program b).unicode = false from rfl]
    simp only [Bool.false_eq_true,ite_false]
    unfold Code.Selected
    dsimp only
    rw [pos]
    exact Scanned.exhausted (i := 1) (p := (program b).code) rfl

theorem mongolian : accepts true 0x180e = true ∧ accepts false 0x180e = false :=
  ⟨rfl,rfl⟩

theorem mark : accepts true 0xfeff = false ∧ accepts false 0xfeff = true :=
  ⟨rfl,rfl⟩

end JsProof.Objects.RegExpSpaceClass
