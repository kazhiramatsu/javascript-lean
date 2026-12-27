import Test262AsyncPromiseIterLex

/-!
Each supported setup creates one fresh object graph. The fixed local names
are introduced at most once. Access to error, callCount and returnCount is
checked against their bindings. The throwing sites capture the saved error
object when requested. Only the explicitly counted actions write.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseIter.Decode
open JsProof.Test262.Runtime (Lexeme)

structure Setup where
  calls : Bool := false
  returns : Bool := false
  saved : Bool := false
  reference : Option (String × Subject) := none

def counters (ts : Tokens) : Setup × Tokens :=
  let call := take [.word "let",.word "callCount",.eq,.number 0,.semi] ts
  let tail := call.getD ts
  let ret := take [.word "let",.word "returnCount",.eq,.number 0,.semi] tail
  ({calls := call.isSome, returns := ret.isSome},ret.getD tail)

def counted (s : Setup) (ts : Tokens) : Option (Bool × Tokens) := do
  if let some rest := take [.word "callCount"] ts then
    guard s.calls
    return (true,← take [.increment,.semi] (← noBreak rest))
  return (false,ts)

def savedError (kind : String) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word kind,.word "error",.eq] ts
  take [.semi] (← errorValue ts)

def thrown (ts : Tokens) : Option Tokens := do
  let tail ← take [.word "throw"] ts
  noBreak tail

def throwSaved (ts : Tokens) : Option Tokens := do
  take [.word "error",.semi] (← thrown ts)

def returnStmt (ts : Tokens) : Option Tokens := do
  noBreak (← take [.word "return"] ts)

def procedure (name : String) (ts : Tokens) : Option Tokens := do
  let rest ← take [.word name] ts
  let start := (take [.colon,.word "function"] rest).getD rest
  take [.lp,.rp,.lc] start

def property (target key : String) (ts : Tokens) : Option Tokens := do
  take [.word "Object",.dot,.word "defineProperty",.lp,.word target,.comma,asciiKey key,.comma,.lc] ts

def endProperty (ts : Tokens) := take [.rc,.rc,.rp,.semi] ts

def guarded : Reader Guarded := fun ts => do
  if let some rest := take [.rc] ts then return (.empty,rest)
  if let some rest := take [.word "$DONE",.lp] ts then
    let (msg,tail) ← quoted rest
    guard (!msg.isEmpty)
    return (.failHost,← take [.rp,.semi,.rc] tail)
  let args ← take [.word "new",.word "Test262Error",.lp] (← thrown ts)
  let (_,rest) ← quoted args
  return (.throwFresh,← take [.rp,.semi,.rc] rest)

def badDone (multi : Bool) : Reader Guarded := fun ts => do
  let ts ← if multi then
      take [.word "Object",.dot,.word "defineProperties",.lp,.word "poisonedDone",
        .comma,.lc,.word "done",.colon,.lc] ts
    else property "poisonedDone" "done" ts
  let ts ← throwSaved (← procedure "get" ts)
  let ts ← if multi then take [.rc,.rc,.comma,.word "value",.colon,.lc] ts else
    property "poisonedDone" "value" (← endProperty ts)
  let (value,ts) ← guarded (← procedure "get" ts)
  let ts ← take (if multi then [.rc,.rc,.rp,.semi] else [.rc,.rp,.semi]) ts
  return (value,ts)

def badValue (s : Setup) (target : String) : Reader Bool := fun ts => do
  let ts ← property target "value" ts
  let (add,ts) ← counted s (← procedure "get" ts)
  return (add,← endProperty (← throwSaved ts))

def finishMethod (s : Setup) : Reader Bool := fun ts => do
  if let some rest := take [.comma,.word "return",.lp,.rp,.lc,.word "returnCount"] ts then
    guard s.returns
    let tail ← if let some rest := take [.addEq,.number 1,.semi] rest then some rest else
      take [.increment,.semi] (← noBreak rest)
    return (true,← take [.lc,.rc,.semi,.rc] (← returnStmt tail))
  return (false,ts)

def setupMethod (s : Setup) (literal : Bool) (name : String) (target : Option String)
    (pull : Next) : Reader Setup := fun ts => do
  let ts ← if literal then take [.word "let",.word name,.eq,.lc] ts else take [.word name] ts
  let ts ← take ([.lb] ++ iteratorKey ++ [.rb]) ts
  let ts ← if literal then some ts else take [.eq,.word "function"] ts
  let ts ← take [.lp,.rp,.lc] ts
  let (enter,ts) ← counted s ts
  let ts ← take [.lc] (← returnStmt ts)
  let (advance,ts) ← counted s (← procedure "next" ts)
  let ts ← match target with
    | none => throwSaved ts
    | some result => do take [.word result,.semi] (← returnStmt ts)
  let (ret,ts) ← finishMethod s (← take [.rc] ts)
  let ts ← take [.rc,.semi,.rc] ts
  let ts ← take (if literal then [.rc,.semi] else [.semi]) ts
  let it : Custom := ⟨enter,advance,pull,ret⟩
  return ({s with saved := true,reference := some (name,.iterator it)},ts)

def iteratorGetter (s : Setup) : Reader Setup := fun ts => do
  let ts ← take [.word "var",.word "poison",.eq,.lb,.rb,.semi] ts
  let saved := savedError "var" ts
  let ts ← take ([.word "Object",.dot,.word "defineProperty",.lp,.word "poison",.comma] ++
    iteratorKey ++ [.comma,.lc]) (saved.getD ts)
  let ts ← thrown (← procedure "get" ts)
  let ts ← if saved.isSome then take [.word "error"] ts else errorValue ts
  let tail ← endProperty (← take [.semi] ts)
  return ({s with saved := saved.isSome,reference := some ("poison",.getter saved.isSome)},tail)

def emptyObject (kind name : String) :=
  take [.word kind,.word name,.eq,.lc,.rc,.semi]

def poisonedValue (kind name : String) :=
  take [.word kind,.word name,.eq,.lc,.word "done",.colon,.word "false",.rc,.semi]

def preamble : Reader Setup := fun ts => do
  let (s,ts) := counters ts
  if let some result := iteratorGetter s ts then return result
  if let some rest := emptyObject "var" "iterStepThrows" ts then
    let rest ← emptyObject "var" "poisonedDone" rest
    let (v,rest) ← badDone false (← savedError "var" rest)
    return ← setupMethod s false "iterStepThrows" (some "poisonedDone") (.badDone v) rest
  if let some rest := emptyObject "var" "iterNextValThrows" ts then
    if let some rest := poisonedValue "var" "poisonedVal" rest then
      let (count,rest) ← badValue s "poisonedVal" (← savedError "var" rest)
      return ← setupMethod s false "iterNextValThrows" (some "poisonedVal") (.badValue count) rest
    return ← setupMethod s false "iterNextValThrows" none .throws (← savedError "var" rest)
  if let some rest := emptyObject "let" "poisonedDone" ts then
    let (v,rest) ← badDone true (← savedError "let" rest)
    return ← setupMethod s true "iterStepThrows" (some "poisonedDone") (.badDone v) rest
  if let some rest := savedError "let" ts then
    let (count,rest) ← badValue s "poisoned" (← poisonedValue "let" "poisoned" rest)
    return ← setupMethod s true "iterNextValThrows" (some "poisoned") (.badValue count) rest
  return (s,ts)

def subject (s : Setup) : Reader Subject := fun ts => do
  if let some (name,arg) := s.reference then return (arg,← take [.word name] ts)
  if let some (v,rest) := literal ts then return (.scalar v,rest)
  if let some rest := take [.lb,.rb] ts then return (.emptyArray,rest)
  if let some rest := errorValue ts then return (.errorObject,rest)
  let ts ← take ([.lc,.lb] ++ iteratorKey ++ [.rb]) ts
  if let some tail := take [.colon] ts then
    let (v,rest) ← literal tail
    return (.property v,← take [.rc] rest)
  let (add,ts) ← counted s (← take [.lp,.rp,.lc] ts)
  let (v,ts) ← literal (← returnStmt ts)
  return (.method add v,← take [.semi,.rc,.rc] ts)

end JsProof.Test262.AsyncPromiseIter.Decode
