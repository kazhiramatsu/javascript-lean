import Syntax
import TestNegativeNames

/-!
ASCII IdentifierName spelling for Script profiles, including Unicode
escapes for ASCII characters. Preserve the escape bit until the parser
knows whether this is a keyword, a binding, or an arbitrary property name.
Input characters are original UTF-8 bytes. A non-ASCII boundary is refused.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Identifier

def shape (s : String) : Bool :=
  match JsProof.bytes s with
  | [] => false
  | c :: cs => idStart c && cs.all idPart

def boundary : List Char → Bool
  | [] => true
  | c :: _ => c.toNat < 128 && !idPart c && c != '\\'

def read (c : Char) (cs : List Char) : Option (String × Bool × List Char) := do
  let (word,tail) ← Negative.Names.readName c cs
  guard (shape word.text && boundary tail.rest)
  return (word.text,word.escaped,tail.rest)

inductive Spells (c : Char) (cs : List Char) : String → Bool → List Char → Prop
  | found (word : Negative.Names.Spelled) (tail : Negative.Tail cs) :
      Negative.Names.readName c cs = some (word,tail) →
      shape word.text = true → boundary tail.rest = true →
      Spells c cs word.text word.escaped tail.rest

theorem read_iff {c cs name escaped rest} :
    read c cs = some (name,escaped,rest) ↔ Spells c cs name escaped rest := by
  unfold read
  constructor
  · intro ok
    cases readName : Negative.Names.readName c cs with
    | none => rw [readName] at ok; cases ok
    | some pair =>
      obtain ⟨w,t⟩ := pair
      rw [readName] at ok
      change (do guard (shape w.text && boundary t.rest); return (w.text,w.escaped,t.rest)) =
        some (name,escaped,rest) at ok
      cases checked : (shape w.text && boundary t.rest) with
      | false => rw [checked] at ok; cases ok
      | true =>
        rw [checked] at ok
        cases ok
        rw [Bool.and_eq_true] at checked
        exact .found w t readName checked.1 checked.2
  · intro witness
    cases witness with
    | found w t parsed valid safe =>
      rw [parsed]
      change (do guard (shape w.text && boundary t.rest); return (w.text,w.escaped,t.rest)) =
        some (w.text,w.escaped,t.rest)
      rw [valid,safe]
      rfl

theorem source {c cs name escaped rest} (seen : read c cs = some (name,escaped,rest)) :
    (∃ used, c :: cs = (c :: used) ++ rest) ∧
    rest.length < (c :: cs).length ∧ shape name = true ∧ boundary rest = true := by
  cases read_iff.mp seen with
  | found word tail _ valid safe =>
    obtain ⟨pre,eq⟩ := tail.suffix.witness
    refine ⟨⟨pre,congrArg (List.cons c) eq⟩,?_,valid,safe⟩
    have len := congrArg List.length eq
    rw [List.length_append] at len
    rw [List.length_cons,len]
    exact Nat.lt_succ_of_le (Nat.le_add_left _ _)

theorem no_continuation {c cs name esc d rest}
    (seen : read c cs = some (name,esc,d :: rest)) :
    d.toNat < 128 ∧ idPart d = false ∧ d ≠ '\\' := by
  have ok := (source seen).2.2.2
  rw [boundary,Bool.and_eq_true,Bool.and_eq_true] at ok
  have notPart := ok.1.2
  have notSlash := ok.2
  refine ⟨of_decide_eq_true ok.1.1,?_,?_⟩
  · cases result : idPart d with
    | false => rfl
    | true => rw [result] at notPart; cases notPart
  · intro eq; cases eq; cases notSlash

end JsProof.Test262.Identifier
