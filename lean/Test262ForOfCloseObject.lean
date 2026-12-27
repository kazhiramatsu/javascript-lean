import Test262ForOfCloseLaws

/-!
The object grammar creates ordinary objects with exactly the
specified data and accessor properties. Each method closes over a
checked declaration. No property name is duplicated. Null, primitive
return results, throwing accessors and noncallable methods are distinct.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Close
open AsyncFromSync (take tight textToken optionalComma)
open JsProof.Test262.Runtime (Lexeme)

def counter : Reader Count
  | ⟨.word "startedCount",_⟩ :: ts => some (.starts,ts)
  | ⟨.word "returnCount",_⟩ :: ts => some (.returns,ts)
  | ⟨.word "returnGets",_⟩ :: ts => some (.gets,ts)
  | ⟨.word "iterationCount",_⟩ :: ts => some (.loops,ts)
  | ⟨.word "finallyCount",_⟩ :: ts => some (.finalized,ts)
  | _ => none

structure Fields where
  counters : List Count := []
  owner : Bool := false
  deriving DecidableEq

def Fields.has (f : Fields) (c : Count) : Bool :=
  f.counters.any fun k => decide (k = c)

def declarations : Nat → Fields → Reader Fields
  | 0,_,_ => none
  | n+1,f,⟨.word "var",_⟩ :: ts => do
    match take [.word "iterable",.eq,.lc,.rc,.semi] ts with
    | some tail =>
      guard (!f.owner)
      declarations n {f with owner := true} tail
    | none =>
      let (field,ts) ← counter ts
      guard (!f.has field)
      let ts ← take [.eq,.number 0,.semi] ts
      declarations n {f with counters := field :: f.counters} ts
  | _+1,f,ts => some (f,ts)

def optionalUpdate (f : Fields) (field : Count) (name : String) (ts : Tokens) :
    Option (Bool × Tokens) := do
  match addOne name ts with
  | some tail => guard (f.has field); pure (true,tail)
  | none => pure (false,ts)

def returning (ts : Tokens) : Option Tokens := do
  tight (← take [.word "return"] ts)

def resultValue : Reader Scalar
  | ⟨.word "null",_⟩ :: ts => some (.null,ts)
  | ts => do
    let (n,tail) ← smallNumber ts
    pure (.num n,tail)

def resultObject (ts : Tokens) : Option (Next × Tokens) := do
  let ts ← take [.lc] ts
  let (operation,ts) ← match take [.word "done",.colon,.word "false",.comma] ts with
  | some tail =>
    match take [.word "get",.word "value",.lp,.rp,.lc] tail with
    | some more =>
      let (err,ts) ← poison more
      pure (Next.valueError err,← take [.rc] ts)
    | none =>
      let (x,ts) ← resultValue (← take [.word "value",.colon] tail)
      pure (.answer x,ts)
  | none =>
    let (x,ts) ← resultValue (← take [.word "value",.colon] ts)
    let ts ← take [.comma,.word "done",.colon,.word "false"] ts
    pure (.answer x,ts)
  pure (operation,← take [.rc,.semi] (optionalComma ts))

def method : List Lexeme := [.word "function",.lp,.rp,.lc]

def readNext (f : Fields) (ts : Tokens) : Option ((Bool × Next) × Tokens) := do
  let ts ← take ([.word "next",.colon] ++ method) ts
  let (inc,ts) ← optionalUpdate f .starts "startedCount" ts
  let (action,ts) ← if let some (err,tail) := poison ts then
    some (Next.error err,tail)
  else do resultObject (← returning ts)
  pure ((inc,action),← take [.rc] ts)

def readCall (f : Fields) (ts : Tokens) : Option (Lookup × Tokens) := do
  let (count,ts) ← optionalUpdate f .returns "returnCount" ts
  let ts ← returning ts
  match take [.lc,.rc,.semi,.rc] ts with
  | some tail => pure (.method count .object,tail)
  | none =>
    let (_,ts) ← smallNumber ts
    pure (.method count .primitive,← take [.semi,.rc] ts)

def readGetter (f : Fields) (ts : Tokens) : Option (Lookup × Tokens) := do
  match addOne "returnGets" ts with
  | some after =>
    guard (f.has .gets)
    let ts ← take [.word "null",.semi,.rc] (← returning after)
    pure (.getterNull,ts)
  | none =>
    let ts ← tight (← take [.word "throw"] ts)
    match take [.lc,.word "name",.colon] ts with
    | some tail =>
      let (name,ts) ← textToken tail
      pure (.getterError (.thrownRecord name),← take [.rc,.semi,.rc] ts)
    | none =>
      let (e,ts) ← testError ts
      pure (.getterError e,← take [.rc] ts)

def readReturn (f : Fields) (ts : Tokens) : Option (Lookup × Tokens) := do
  match take [.word "get",.word "return",.lp,.rp,.lc] ts with
  | some tail => readGetter f tail
  | none =>
    let ts ← take [.word "return",.colon] ts
    match take method ts with
    | some tail => readCall f tail
    | none =>
      match textToken ts with
      | some (s,tail) => pure (.text s,tail)
      | none =>
        let (n,ts) ← smallNumber ts
        pure (.number n,ts)

def objectCode (f : Fields) (ts : Tokens) : Option (Producer × Tokens) := do
  let ts ← take ([.word "iterable",.lb,.word "Symbol",.dot,.word "iterator",.rb,.eq] ++ method) ts
  let ts ← take [.lc] (← returning ts)
  let ((start,next),ts) ← readNext f ts
  let (lookup,ts) ← if let some more := take [.comma] ts then
    match take [.rc] more with
    | some _ => some (Lookup.missing,more)
    | none => readReturn f more
  else some (.missing,ts)
  let ts ← take [.rc,.semi,.rc,.semi] (optionalComma ts)
  pure (.object ⟨start,next,lookup⟩,ts)

end JsProof.Test262.ForOf.Close
