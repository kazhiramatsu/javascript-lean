import Test262JSONRawEmpty
import Test262JSONStringNumberRead
import Test262BigIntRadix

/-! Convert primitive arguments before the boundary and grammar checks.
Number arguments undergo binary64 rounding followed by Number::toString.
BigInts use the exact decimal spelling. A Symbol fails ToString. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONRaw
open Objects
open Objects.JSONRaw (State)
open Objects.Assign (bind_some_iff)
open Values (Text Datum)

inductive Argument where
  | plain (v : Datum)
  | number (x : JSONDecimal.Literal)
  | symbol (description : Option Text)
  | empty (array : Bool)
  deriving Repr, Lean.ToExpr

def initial : State := ⟨ModuleJSON.Data.initial.nodes,[]⟩

def render : Datum → Option Text
  | .big z => some (BigIntRadix.render 10 z)
  | d => JSONDirect.stringify d

inductive Stringified : Datum → Text → Prop where
  | integer : BigIntRadix.Spells 10 z xs → Stringified (.big z) xs
  | standard : JSONDirect.AsText d xs → Stringified d xs

theorem rendered {d xs} (ok : render d = some xs) : Stringified d xs := by
  cases d with
  | big z => cases ok; exact .integer ((BigIntRadix.render_iff ⟨by decide,by decide⟩).mp rfl)
  | _ => exact .standard (JSONDirect.as_text ok)

def text : Argument → Option (Option Text)
  | .symbol _ => some none
  | .empty array => some (some (emptyText array))
  | .plain d => do return some (← render d)
  | .number x => do return some (← render (.number (← JSONDecimal.convert x)))

inductive Coerced : Argument → Option Text → Prop where
  | symbol : Coerced (.symbol description) none
  | empty : FromEmpty array xs → Coerced (.empty array) (some xs)
  | plain : Stringified d xs → Coerced (.plain d) (some xs)
  | number : JSONDecimal.Converts x n → Stringified (.number n) xs →
      Coerced (.number x) (some xs)

theorem coerced {a source} (ok : text a = some source) : Coerced a source := by
  cases a with
  | symbol => cases ok; exact .symbol
  | empty => cases ok; exact .empty (empty_text _)
  | plain =>
    rw [text] at ok
    obtain ⟨_,cast,last⟩ := bind_some_iff.mp ok
    cases last
    exact .plain (rendered cast)
  | number =>
    rw [text] at ok
    obtain ⟨_,rounded,ok⟩ := bind_some_iff.mp ok
    obtain ⟨_,cast,last⟩ := bind_some_iff.mp ok
    cases last
    exact .number (JSONDecimal.convert_iff.mp rounded) (rendered cast)

def invoke (s : State) (arg : Argument) : Option Result := do
  match ← text arg with
  | none => return .typeError
  | some xs => construct s xs

inductive Called (s : State) (arg : Argument) : Result → Prop where
  | abrupt : Coerced arg none → Called s arg .typeError
  | parse : Coerced arg (some xs) → Constructed s xs out → Called s arg out

theorem called {s arg out} (ok : invoke s arg = some out) : Called s arg out := by
  unfold invoke at ok
  obtain ⟨someText,cast,last⟩ := bind_some_iff.mp ok
  cases someText with
  | none => cases last; exact .abrupt (coerced cast)
  | some => exact .parse (coerced cast) (constructed last)

theorem source {s arg i t} (ok : invoke s arg = some (.made i t)) :
    ∃ xs, Coerced arg (some xs) ∧ Valid xs ∧ Objects.JSONRaw.create s xs = (i,t) ∧
      Objects.JSONRaw.isRaw t (.object i) = true ∧
      t.node i = some (Objects.JSONRaw.frozen xs) := by
  unfold invoke at ok
  obtain ⟨someText,cast,last⟩ := bind_some_iff.mp ok
  cases someText with
  | none => cases last
  | some xs => exact ⟨xs,coerced cast,no_error last⟩

theorem faithful {s arg i t} (valid : Objects.JSONRaw.Coherent s)
    (ok : invoke s arg = some (.made i t)) : Objects.JSONRaw.Coherent t := by
  obtain ⟨xs,_,_,same,_,_⟩ := source ok
  have good := Objects.JSONRaw.preserves valid xs
  rw [same] at good
  exact good

end JsProof.Test262.JSONRaw
