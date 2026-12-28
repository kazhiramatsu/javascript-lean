import Test262TryBindingsLaws
import Test262ParameterScopeRead
import Test262AsyncFromSyncSyntax

/-!
Nested function declarations and the single call site are parsed independently. A line terminator after throw or return fails. Any extra argument, different binding name or unread suffix fails. The checker discharges an ordinary function call and checks SameValue on the propagated result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryBindings
open AsyncFromSync (Tokens take start tight)
open JsProof.Values (Datum)
open GeneratorMeta (unpack repack)

abbrev lex := AsyncFromSync.lexAll
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)
abbrev value := ParameterScope.Read.literal

def declaration : Reader (Option Datum) := fun ts => do
  if let some rest := take [.word "var",.word "x",.eq] ts then
    let (v,endTokens) ← value rest
    return (some v,← take [.semi] endTokens)
  pure (none,ts)

def returns : Reader Origin := fun ts => do
  let ts ← take [.word "try",.lc] ts
  let ts ← take [.word "o",.semi,.rc,.word "catch",.lp,.word "e",.rp,.lc] (← start "throw" ts)
  let ts ← start "return" ts
  if let some rest := take [.word "e",.dot,.word "x",.semi,.rc,.rc] ts then
    return (.property,rest)
  pure (.binding,← take [.word "x",.semi,.rc,.rc] ts)

def supplied (param : Bool) : Reader (Option Datum) := fun ts => do
  let ts ← take [.word "innerf",.lp,.word "o"] (← start "return" ts)
  let (arg,ts) ← if param then do
      let (v,tail) ← value (← take [.comma] ts)
      pure (some v,tail)
    else pure (none,ts)
  pure (arg,← take [.rp,.semi,.rc] ts)

def payload : Reader (Option Datum) := fun ts => do
  let ts ← take [.word "assert",.dot,.word "sameValue",.lp,.word "f",.lp,.lc] ts
  if let some tail := take [.rc,.rp,.comma] ts then return (none,tail)
  let (v,ts) ← value (← take [.word "x",.colon] ts)
  pure (some v,← take [.rc,.rp,.comma] ts)

def parse (ts : Tokens) : Option Program := do
  let (outer,ts) ← declaration (← take [.word "function",.word "f",.lp,.word "o",.rp,.lc] ts)
  let ts ← take [.word "function",.word "innerf",.lp,.word "o"] ts
  let (param,ts) := match take [.comma,.word "x"] ts with
    | none => (false,ts)
    | some remaining => (true,remaining)
  let (inner,ts) ← declaration (← take [.rp,.lc] ts)
  let (origin,ts) ← returns ts
  let (arg,ts) ← supplied param ts
  let (field,ts) ← payload ts
  let (x,ts) ← value ts
  let [] ← take [.rp,.semi] ts | none
  pure ⟨outer,arg,inner,field,origin,x⟩

def check (p : Program) :=
  match innerCall p.origin 1 p.heap with
  | some (.ok (.primitive a),_) => Harness.same a p.expected
  | _ => false

def Observed (p : Program) : Prop := Called p.origin 1 p.heap p.expected p.heap

theorem check_iff {p : Program} : check p = true ↔ Observed p := by
  constructor
  · intro hit
    unfold check at hit
    cases run : innerCall p.origin 1 p.heap with
    | none => rw [run] at hit;cases hit
    | some out =>
      rw [run] at hit
      obtain ⟨v,t⟩ := out
      cases v with
      | error => cases hit
      | ok x =>
        cases x with
        | primitive a =>
          have eq := (Harness.same_iff a p.expected).mp hit
          rw [eq] at run
          have got := returned_iff.mp run
          rw [← unchanged got] at got
          exact got
        | _ => cases hit
  · intro result
    unfold check
    rw [returned_iff.mpr result]
    exact (Harness.same_iff _ _).mpr rfl

end JsProof.Test262.TryBindings
