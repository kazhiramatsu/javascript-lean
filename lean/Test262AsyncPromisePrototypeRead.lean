import Test262AsyncPromisePrototypeHook

/-!
The reader matches the descriptor form, original array receiver, finally deletion and complete observer chain. Unsupported expressions or ambiguous names have no successful parse.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromisePrototype
open PromiseMethod (Scope take variableId sameLine)

abbrev Tokens := PromiseMethod.Tokens
abbrev Reader (α : Type) := PromiseMethod.Reader α
def lexAll := PromiseMethod.lexAll

def operation : Reader Product
  | ⟨.word "all",_⟩::rest => some (.all,rest)
  | ⟨.word "allSettled",_⟩::rest => some (.settled,rest)
  | _ => none

def thenFn (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "Array",.dot,.word "prototype",.dot,.word "then",.eq,
    .word "function",.lp] ts
  let (x,ts) ← variableId ts
  guard (x != "value")
  take [.rp,.lc,.word x,.lp,.word "value",.rp,.semi,.rc,.semi] ts

def descriptor := take [.word "Object",.dot,.word "defineProperty",.lp,
  .word "Array",.dot,.word "prototype",.comma]

-- Both descriptor syntaxes are methods of an ordinary descriptor object.
-- The get or set property holds a function value with no formal parameters.
def throwing (ts : Tokens) : Option Tokens := do
  let start := take [.colon,.word "function"] ts
  let tail ← take [.lp,.rp,.lc,.word "throw"] (start.getD ts)
  guard (sameLine tail)
  return tail

def readHook : Reader Hook := fun ts => do
  if let some rest := thenFn ts then return (.call,rest)
  let ⟨.str key,_⟩::tail ← descriptor ts | none
  guard (key == [116,104,101,110])
  let tail ← throwing (← take [.comma,.lc,.word "get"] tail)
  return (.get,← take [.word "value",.semi,.rc,.comma,.word "configurable",
    .colon,.word "true",.rc,.rp,.semi] tail)

def inherited : Reader (Product × Pattern) := fun ts => do
  let (hook,tail) ← readHook (← take [.word "var",.word "value",.eq,.lc,.rc,.semi,
    .word "var",.word "promise",.semi,.word "try",.lc] ts)
  let (op,tail) ← operation (← take [.word "promise",.eq,.word "Promise",.dot] tail)
  let tail ← take [.lp,.lb,.rb,.rp,.semi,.rc,.word "finally",.lc,.word "delete",
    .word "Array",.dot,.word "prototype",.dot,.word "then",.semi,.rc,.word "promise"] tail
  return ((op,.inherited hook),tail)

def readSetter : Reader (Product × Pattern) := fun ts => do
  let ⟨.number 0,_⟩::tail ← descriptor ts | none
  let tail ← throwing (← take [.comma,.lc,.word "set"] tail)
  let (.testError,tail) ← PromiseMethod.expr {} tail | none
  let (op,tail) ← operation (← take [.semi,.rc,.rc,.rp,.semi,.word "Promise",.dot] tail)
  let (.literal x,tail) ← PromiseMethod.literal (← take [.lp,.lb] tail) | none
  return ((op,.indexed x),← take [.rb,.rp] tail)

inductive Role where
  | report | expected | failure | same | done | invalid
  deriving Repr, DecidableEq

def role : PromiseMethod.Handler → Role
  | .callback [.report (.literal .undef)] => .report
  | .callback [.report (.literal (.text (_::_)))] => .failure
  | .callback [.unless (.strict .argument (.read "value")) (_::_),
      .report (.literal .undef)] => .expected
  | .callback [.assert (.same .argument (.read "value"))] => .same
  | .done => .done
  | _ => .invalid

def paired (yes no : Role) : Bool → Bool
  | true => (yes == .same && no == .failure) || (yes == .failure && no == .same)
  | false => (yes == .expected && no == .failure) || (yes == .failure && no == .expected)

def File.valid (f : File) : Bool :=
  match f.change with
  | .indexed _ => role f.yes == .report && role f.no == .done && !f.chained
  | .inherited _ => paired (role f.yes) (role f.no) f.chained

def readFile : Reader File := fun ts => do
  let ((op,change),tail) ← inherited ts <|> readSetter ts
  let s : Scope := match change with
    | .indexed _ => {}
    | .inherited _ => {globals := ["value","promise"]}
  let (.thenPair yes no,tail) ← PromiseMethod.link s "then" (← take [.dot,.word "then",.lp] tail)
    | none
  let notice := take [.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp] tail
  return (⟨op,change,yes,no,notice.isSome⟩,← take [.semi] (notice.getD tail))

def parse (ts : Tokens) : Option File := do
  let (f,[]) ← readFile ts | none
  guard f.valid
  return f

theorem parse_iff {ts : Tokens} {f : File} :
    parse ts = some f ↔ readFile ts = some (f,[]) ∧ f.valid = true := by
  unfold parse
  constructor
  · intro ok
    obtain ⟨⟨_,tail⟩,read,ok⟩ := Async.bind_some ok
    cases tail with
    | cons => cases ok
    | nil =>
      obtain ⟨valid,ok⟩ := AsyncPromiseIter.guardSome ok
      cases ok
      exact ⟨read,valid⟩
  · rintro ⟨read,valid⟩
    rw [read]
    change (guard f.valid >>= fun _ => some f) = some f
    rw [valid]
    rfl

end JsProof.Test262.AsyncPromisePrototype
