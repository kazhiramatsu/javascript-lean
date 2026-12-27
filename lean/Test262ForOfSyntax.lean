import Test262ForOfLoop

/-!
Read the generator and the loop body. Fixed local names keep all
references distinct from the harness. Explicit statement terminators
and the standard restricted line breaks are checked at every transfer.
The throw statements following an abrupt transfer remain in the AST.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf
open JsProof.Test262.Runtime (Lexeme)
open AsyncFromSync (take tight numberToken textToken)

def smallNumber (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,ts) ← numberToken ts
  guard (n ≤ 1000)
  pure (n,ts)

def semi : Tokens → Option Tokens := take [.semi]

def testError (ts : Tokens) : Option (Fault × Tokens) := do
  let ts ← take [.word "new",.word "Test262Error",.lp] ts
  let (msg,ts) := match textToken ts with
    | some (s,more) => (some s,more)
    | none => (none,ts)
  let ts ← take [.rp,.semi] ts
  pure (.test msg,ts)

def poison (ts : Tokens) : Option (Fault × Tokens) := do
  testError (← tight (← take [.word "throw"] ts))

def readSource : Nat → Reader Source
  | _,⟨.rc,_⟩ :: ts => some (⟨[],none,false⟩,ts)
  | n+1,⟨.word "yield",_⟩ :: ts => do
    let (x,ts) ← if let some more := semi ts then
      some (Completions.Scalar.undef,more)
    else do
      let (i,more) ← smallNumber (← tight ts)
      pure (.num i,← semi more)
    let (rest,ts) ← readSource n ts
    pure ({rest with values := x :: rest.values},ts)
  | _,ts => do
    let (err,ts) ← poison ts
    let ts ← take [.rc] ts
    pure (⟨[],some err,false⟩,ts)

def valuesPrefix : List Lexeme :=
  [.word "function",.star,.word "values",.lp,.rp,.lc]

def values (ts : Tokens) : Option (Source × Tokens) := do
  let ts ← take valuesPrefix ts
  readSource ts.length ts

def produce (x : String) :=
  take [.word "var",.word x,.eq,.word "values",.lp,.rp,.semi]

def initializeVar (x : String) (v : Lexeme) :=
  take [.word "var",.word x,.eq,v,.semi]

def increment (x : String) (ts : Tokens) : Option Tokens := do
  take [.increment,.semi] (← tight (← take [.word x] ts))

def addOne (x : String) := take [.word x,.addEq,.number 1,.semi]

def assertion (x : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let ts ← take [.word "assert",.dot,.word "sameValue",.lp,.word x,.comma] ts
  let (n,ts) ← smallNumber ts
  let ts ← take [.rp,.semi] ts
  pure (n,ts)

def head (x xs : String) :=
  take [.word "for",.lp,.word "var",.word x,.word "of",.word xs,.rp,.lc]

inductive Wrapper where
  | script | labelled (flag : Bool) | invoke | expectThrow
  deriving DecidableEq, Lean.ToExpr

def target (scope : Wrapper) (ts : Tokens) : Option (Option String × Tokens) := do
  match semi ts with
  | some more => pure (none,more)
  | none =>
    let .labelled _ := scope | none
    let tail ← take [.word "outer",.semi] (← tight ts)
    pure (some "outer",tail)

def transfer (scope : Wrapper) : Reader Exit
  | ⟨.word "break",_⟩ :: ts => do
    let (label,ts) ← target scope ts
    pure (.stop label none,ts)
  | ⟨.word "continue",_⟩ :: ts => do
    let (label,ts) ← target scope ts
    pure (.next label none,ts)
  | ⟨.word "return",_⟩ :: ts => do
    guard (scope = .invoke)
    let (n,ts) ← smallNumber (← tight ts)
    pure (.leave (.num n),← semi ts)
  | ⟨.word "throw",_⟩ :: ts => do
    guard (scope = .expectThrow)
    let ts ← take [.word "error",.semi] (← tight ts)
    pure (.raised .custom,ts)
  | _ => none

def act (scope : Wrapper) : Reader Act
  | ⟨.rc,line⟩ :: ts => some (.nothing,⟨.rc,line⟩ :: ts)
  | ⟨.word "throw",_⟩ :: ts => do
    let ts ← tight ts
    match take [.word "new",.word "Error",.lp,.rp,.semi] ts with
    | some tail => pure (.raise .ordinary,tail)
    | none =>
      let (err,tail) ← testError ts
      pure (.raise err,tail)
  | ts => do
    let ts ← increment "i" ts
    let (step,ts) ← transfer scope ts
    let (error,ts) ← poison ts
    pure (.count step error,ts)

def chunk (scope : Wrapper) (ts : Tokens) : Option (Act × Tokens) := do
  let (body,tail) ← act scope ts
  pure (body,← take [.rc] tail)

def optionalChunk (scope : Wrapper) (opening : List Lexeme) (ts : Tokens) :
    Option (Option Act × Tokens) := do
  match take opening ts with
  | some more =>
    let (body,tail) ← chunk scope more
    pure (some body,tail)
  | none => pure (none,ts)

def catchStart : List Lexeme := [.word "catch",.lp,.word "err",.rp,.lc]

def region (scope : Wrapper) (ts : Tokens) : Option (Region × Tokens) := do
  match take [.word "try",.lc] ts with
  | some more =>
    let (body,ts) ← chunk scope more
    let (handler,ts) ← optionalChunk scope catchStart ts
    let (fin,ts) ← optionalChunk scope [.word "finally",.lc] ts
    guard (handler.isSome || fin.isSome)
    let (err,ts) ← poison ts
    pure (.guarded body handler fin err,← take [.rc] ts)
  | none =>
    let (body,tail) ← chunk scope ts
    pure (.direct body,tail)

end JsProof.Test262.ForOf
