import ObjectIntlDigitsOperand

/-!
Split a complete constructor trace at the observed Get, without
requiring the value or identity of the user object to reduce when
checking the default lookups. The intervening conversion runs before
the remaining keys and can change the heap seen by them.
-/
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Digits.Operand
open Sequence (Trace)
open Options (names)
open ArrayCallback (indexValue)
open Locales (text)

variable {m : Mode} {x : Source} {c : Strings.Codec} {sym : SymbolId}

def prior (m : Mode) := (names .number).take (if m = .increment then 14 else 17)
def later (m : Mode) := (names .number).drop (if m = .increment then 15 else 18)
theorem segments (m : Mode) : names .number = prior m ++ m.last::later m := by cases m <;> rfl

def before (m : Mode) (x : Source) := write (start m x) m.first
def gotten (m : Mode) (x : Source) := write (before m x) m.last
def after (m : Mode) (x : Source) :=
  if x.user then emit (gotten m x) .primitive else gotten m x

def translate (c : Strings.Codec) (sym : SymbolId) (m : Mode) (x : Source) :
    Sequence.Convert Log := fun h k v => do
  if k ≠ m.last ∨ v = .undef then return h
  match m with
  | .increment =>
    let (.normal n,t) ← Strings.toNumber (ops c sym .increment x) h v | none
    guard (n = .ofNat x.step)
    return t
  | .trailing =>
    let (.normal s,t) ← Strings.toText (ops c sym .trailing x) h v | none
    guard (text s = x.result .trailing)
    return t

def Segment (c : Strings.Codec) (sym : SymbolId) (m : Mode) (x : Source) :=
  Trace (call m x) (translate c sym m x) 1 (replies m x)

theorem prefixReads (c : Strings.Codec) (sym : SymbolId) (m : Mode) (x : Source) :
    Segment c sym m x (prior m) (start m x) (before m x) := by
  apply Sequence.traced
  cases m <;> rfl

theorem suffixReads (c : Strings.Codec) (sym : SymbolId) (m : Mode) (x : Source) :
    Segment c sym m x (later m) (after m x) (after m x) := by
  apply Sequence.traced
  cases m <;> cases x <;> rfl

theorem lastRead (m : Mode) (x : Source) :
    Get (call m x) (before m x) 1 (Options.field m.last) (.object 1) 2
      (.normal x.input,gotten m x) := by
  cases m <;> exact get_iff.mpr rfl

theorem append {S} {call : Calls S} {apply i expected a b h t z}
    (first : Trace call apply i expected a h t) (rest : Trace call apply i expected b t z) :
    Trace call apply i expected (a++b) h z := by
  induction first with
  | done => exact rest
  | next read step _ ih => exact .next read step (ih rest)

theorem complete (atKey : translate c sym m x (gotten m x) m.last x.input =
    some (after m x)) : Segment c sym m x (names .number) (start m x) (after m x) := by
  have eq : replies m x m.last = x.input := by cases m <;> rfl
  rw [segments m]
  apply append (prefixReads c sym m x)
  exact .next (by rw [eq]; exact lastRead m x) (by rw [eq]; exact atKey) (suffixReads c sym m x)

end JsProof.Objects.Intl.Digits.Operand
