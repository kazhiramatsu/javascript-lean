import ObjectIntlDigitsPhases
import ObjectArrayDescriptor

/-!
The constructor uses a number or string hint. Concatenating a
diagnostic uses the default hint, so the byText case starts with the
inherited valueOf, which returns the object before the own toString.
Both user conversions are visible, even on a successful assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Digits.Operand
open Values (Text)
open Options (ascii)
open ArrayCallback (indexValue)
open ArrayCallback.Dense (buffer)
open Locales (text)
open Assign (lengthKey indexKey)

def Converted (c : Strings.Codec) (sym : SymbolId) (m : Mode) (x : Source) :=
  (x.input = .undef ∧ after m x = gotten m x) ∨
  match m with
  | .increment => Strings.Coerced (ops c sym m x) (gotten m x) x.input .number c.asNumber
    (.normal (.ofNat x.step),after m x)
  | .trailing => ∃ s, Strings.Coerced (ops c sym m x) (gotten m x) x.input .string c.asText
    (.normal s,after m x) ∧ text s = x.result m

theorem translated {c sym m x} (ok : Converted c sym m x) :
    translate c sym m x (gotten m x) m.last x.input = some (after m x) := by
  rcases ok with ⟨nil,same⟩|ok
  · unfold translate
    rw [ite_eq_left (Or.inr nil),same]
    rfl
  by_cases nil : x.input = .undef
  · cases x <;> cases nil <;> cases m <;> rfl
  have reads : ¬ (m.last ≠ m.last ∨ x.input = .undef) :=
    fun wrong => nil (wrong.resolve_left (fun bad => bad rfl))
  unfold translate
  rw [ite_eq_right reads]
  cases m with
  | increment =>
    have got : Strings.toNumber (ops c sym .increment x) (gotten .increment x) x.input =
        some (.normal (.ofNat x.step),after .increment x) := Strings.coerce_iff.mpr ok
    dsimp only
    refine Assign.bind_some_iff.mpr ⟨_,got,?_⟩
    dsimp only
    rw [guard,ite_eq_left rfl]; rfl
  | trailing =>
    obtain ⟨s,conv,eq⟩ := ok
    have got : Strings.toText (ops c sym .trailing x) (gotten .trailing x) x.input =
        some (.normal s,after .trailing x) := Strings.coerce_iff.mpr conv
    dsimp only
    refine Assign.bind_some_iff.mpr ⟨_,got,?_⟩
    dsimp only
    rw [guard,ite_eq_left eq]; rfl

def final (m : Mode) (x : Source) :=
  let h := after m x
  match x with
  | .byNumber => emit h .primitive
  | .byText => emit (emit h .inherited) .primitive
  | _ => h

theorem message (sym : SymbolId) (m : Mode) (x : Source) :
    Conversion.Exotic.Converts (convert m x) sym (after m x) none x.input
      (.normal x.primitive,final m x) := by
  cases x <;> exact Conversion.Exotic.run_iff.mp rfl

def array (xs : List Text) := buffer (some 0) (xs.map text)
def pushed (xs : List Text) (k : Text) :=
  Arrays.Element (array xs) xs.length true (indexKey xs.length)
    (.full (.fresh (text k))) (array (xs ++ [k]))

def seen (m : Mode) (x : Source) (k : Key) (v : Value) :=
  ∀ f, Get f (final m x) 8 k (.object 8) 1 (.normal v,final m x)

structure Logged (m : Mode) (x : Source) : Prop where
  low : pushed [] (ascii m.first)
  high : pushed [ascii m.first] (ascii m.last)
  names : (final m x).extra.names = [ascii m.first,ascii m.last]
  length : seen m x lengthKey (indexValue 2)
  first : seen m x (indexKey 0) (text (ascii m.first))
  last : seen m x (indexKey 1) (text (ascii m.last))

theorem logged (m : Mode) (x : Source) : Logged m x := by
  refine ⟨Arrays.element_iff.mp ?_,Arrays.element_iff.mp ?_,?_,fun _ => get_iff.mpr ?_,
    fun _ => get_iff.mpr ?_,fun _ => get_iff.mpr ?_⟩
  · cases m <;> rfl
  · cases m <;> rfl
  all_goals cases x <;> rfl

end JsProof.Objects.Intl.Digits.Operand
