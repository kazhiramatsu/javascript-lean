import Test262ComputedSyntax

/-!
A function used only as a key is observable through its exact source text.
Capture that spelling before ordinary whitespace elimination. The grammar
handles anonymous functions and parameterless arrows with empty bodies.
The default HostHasSourceTextAvailable result is assumed.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.WithComputed
open Values Objects

namespace FunctionSource

inductive Part where
  | char (c : Char)
  | gap (sameLine : Bool)

def expected : Form → List Part
  | .ordinary =>
    (bytes "function").map Part.char ++
      [.gap false,.char '(',.gap false,.char ')',.gap false,.char '{',.gap false,.char '}']
  | .arrow =>
    [.char '(',.gap false,.char ')',.gap true,.char '=',.char '>',
      .gap false,.char '{',.gap false,.char '}']

private def blank (sameLine : Bool) (c : Char) : Bool :=
  if sameLine then c == ' ' || c == '\t' else whitespace c

private def trivia (sameLine : Bool) : List Char → List Char × List Char
  | [] => ([],[])
  | c :: cs =>
    if blank sameLine c then
      let (before,rest) := trivia sameLine cs
      (c :: before,rest)
    else ([],c :: cs)

private theorem trivia_source (sameLine : Bool) (cs : List Char) :
    cs = (trivia sameLine cs).1 ++ (trivia sameLine cs).2 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [trivia]
    cases blank sameLine c with
    | false => rfl
    | true =>
      cases h : trivia sameLine cs with
      | mk before rest =>
        rw [h] at ih
        exact congrArg (List.cons c) ih

def take : List Part → List Char → Option (List Char × List Char)
  | [],cs => some ([],cs)
  | .char x :: todo,c :: cs => do
    guard (x = c)
    let (matched,rest) ← take todo cs
    return (c :: matched,rest)
  | .char _ :: _, [] => none
  | .gap sameLine :: todo,cs => do
    let (space,tail) := trivia sameLine cs
    let (matched,rest) ← take todo tail
    return (space ++ matched,rest)

theorem take_source {parts cs used rest} (ok : take parts cs = some (used,rest)) :
    cs = used ++ rest := by
  induction parts generalizing cs used with
  | nil =>
    cases ok
    rfl
  | cons part parts ih =>
    cases part with
    | char x =>
      cases cs with
      | nil => cases ok
      | cons c cs =>
        rw [take] at ok
        by_cases same : x = c
        · cases same
          have yes : (guard (x = x) : Option Unit) = some () := by
            unfold guard
            rw [ite_eq_left (rfl : x = x)]
            rfl
          rw [yes] at ok
          have h : (do let (matched,rest) ← take parts cs; return (x :: matched,rest)) =
              some (used,rest) := ok
          cases tail : take parts cs with
          | none => rw [tail] at h; cases h
          | some pair =>
            obtain ⟨matched,more⟩ := pair
            rw [tail] at h
            cases h
            exact congrArg (List.cons _) (ih tail)
        · have bad : (guard (x = c) : Option Unit) = none := by
            unfold guard
            rw [ite_eq_right same]
            rfl
          rw [bad] at ok; cases ok
    | gap sameLine =>
      have source := trivia_source sameLine cs
      rw [take] at ok
      cases split : trivia sameLine cs with
      | mk space tail =>
        rw [split] at source ok
        change (do let (matched,rest) ← take parts tail; return (space ++ matched,rest)) =
          some (used,rest) at ok
        cases scanned : take parts tail with
        | none => rw [scanned] at ok; cases ok
        | some pair =>
          obtain ⟨matched,more⟩ := pair
          rw [scanned] at ok
          cases ok
          change cs = space ++ tail at source
          rw [source,ih scanned,List.append_assoc]

def capture (form : Form) (cs : List Char) : Option (SourceFunction × List Char) := do
  let (chars,tail) ← take (expected form) cs
  return (⟨form,chars.map Char.toNat⟩,tail)

theorem exact_spelling {form cs f rest} (ok : capture form cs = some (f,rest)) :
    ∃ chars, cs = chars ++ rest ∧ take (expected form) cs = some (chars,rest) ∧
      f.kind = form ∧ f.spelling = chars.map Char.toNat := by
  unfold capture at ok
  cases scan : take (expected form) cs with
  | none => rw [scan] at ok; cases ok
  | some pair =>
    obtain ⟨chars,more⟩ := pair
    rw [scan] at ok
    cases ok
    exact ⟨chars,take_source scan,rfl,rfl,rfl⟩

end FunctionSource

end JsProof.Test262.Classes.WithComputed
