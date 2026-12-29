import Test262JSONTokens

/-! Predictive grammar for a complete JSON text. A first array element
or object member is optional. After a comma the next value or member is
mandatory. Cursor exhaustion never counts as a syntax error. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONGrammar
open Values
open Objects.Assign (bind_some_iff)

inductive Need where
  | value | firstItem | afterItem | firstKey | key | colon | afterMember
  deriving Repr

abbrev Stack := List Need

def value (tail : Stack) : Token → Option Stack
  | .scalar _ => some tail
  | .square => some (.firstItem :: tail)
  | .brace => some (.firstKey :: tail)
  | _ => none

def shift : Stack → Token → Option Stack
  | .value :: tail,t => value tail t
  | .firstItem :: tail,.squareEnd => some tail
  | .firstItem :: tail,t => value (.afterItem :: tail) t
  | .afterItem :: tail,.squareEnd => some tail
  | .afterItem :: tail,.comma => some (.value :: .afterItem :: tail)
  | .firstKey :: tail,.braceEnd => some tail
  | .firstKey :: tail,.scalar (.text _)
  | .key :: tail,.scalar (.text _) => some (.colon :: .value :: .afterMember :: tail)
  | .colon :: tail,.colon => some tail
  | .afterMember :: tail,.braceEnd => some tail
  | .afterMember :: tail,.comma => some (.key :: tail)
  | _,_ => none

inductive Derives : Stack → Text → Prop where
  | done (endOfText : trim xs = []) : Derives [] xs
  | more (lex : token (trim xs) = some (t,rest))
      (production : shift stack t = some todo) (tail : Derives todo rest) : Derives stack xs

def final (todo : Stack) (xs : Text) := todo.isEmpty && (trim xs).isEmpty

def advance (todo : Stack) (xs : Text) : Option (Stack × Text) := do
  let (t,tail) ← token (trim xs)
  return (← shift todo t,tail)

def recognize : Nat → Stack → Text → Option Bool
  | 0,_,_ => none
  | fuel+1,todo,xs =>
    if final todo xs then some true
    else match advance todo xs with
      | none => some false
      | some (more,tail) => recognize fuel more tail

theorem complete {todo xs} (ended : final todo xs = true) : Derives todo xs := by
  cases todo with
  | cons => cases ended
  | nil =>
    apply Derives.done
    unfold final at ended
    cases trimmed : trim xs with
    | nil => rfl
    | cons => rw [trimmed] at ended; cases ended

theorem unfold_step {todo xs} (openGoal : final todo xs = false) :
    Derives todo xs ↔ ∃ items rest, advance todo xs = some (items,rest) ∧ Derives items rest := by
  constructor
  · intro proof
    cases proof with
    | done endOfText => rw [final,endOfText] at openGoal; cases openGoal
    | more lex production tail =>
      refine ⟨_,_,?_,tail⟩
      rw [advance,lex]
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [production]
      rfl
  · rintro ⟨items,rest,step,tail⟩
    unfold advance at step
    obtain ⟨⟨t,cs⟩,lex,step⟩ := bind_some_iff.mp step
    obtain ⟨more,production,eq⟩ := bind_some_iff.mp step
    cases eq
    exact .more lex production tail

theorem recognized {fuel todo xs b} (run : recognize fuel todo xs = some b) :
    Derives todo xs ↔ b = true := by
  induction fuel generalizing todo xs with
  | zero => cases run
  | succ n ih =>
    rw [recognize] at run
    cases ended : final todo xs with
    | true =>
      rw [ended] at run
      cases run
      exact ⟨fun _ => rfl, fun _ => complete ended⟩
    | false =>
      rw [ended] at run
      rw [unfold_step ended]
      cases step : advance todo xs with
      | none =>
        rw [step] at run
        cases run
        exact ⟨(fun ⟨_,_,h,_⟩ => by cases h), (fun h => by cases h)⟩
      | some next =>
        obtain ⟨more,rest⟩ := next
        rw [step] at run
        have tail := ih (todo:=more) (xs:=rest) run
        constructor
        · rintro ⟨items,cs,ok,proof⟩
          cases ok
          exact tail.mp proof
        · intro yes
          exact ⟨_,_,rfl,tail.mpr yes⟩

def Valid (text : Text) := Derives [.value] text

def valid (text : Text) := recognize (text.length+1) [.value] text

theorem syntax_error {text} (no : valid text = some false) : ¬ Valid text := by
  intro formal
  cases (recognized no).mp formal

theorem syntax_valid {text} (yes : valid text = some true) : Valid text :=
  (recognized yes).mpr rfl

end JsProof.Test262.JSONGrammar
