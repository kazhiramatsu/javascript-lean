import Test262AsyncMetaTerms

/-!
The declaration subset has no writes, eval, arbitrary computed keys
or unbound aliases. The constructor binding must be obtained from a fresh
async generator function prototype. All methods other than the terminal
identity probe are inspected as values and never resumed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncMeta
open GeneratorMeta (Term Trial Command Probe)

def boolToken : Reader Bool
  | ⟨.word "true",_⟩ :: rest => some (true,rest)
  | ⟨.word "false",_⟩ :: rest => some (false,rest)
  | _ => none

inductive Expected where
  | omitted
  | literal (d : Values.Datum)
  | reference (name : String)
  deriving Repr

def expectation (ts : Tokens) : Option (Expected × Tokens) := do
  match take [.word "value",.colon] ts with
  | none => pure (.omitted,ts)
  | some ts =>
    match literal ts with
    | some (value,ts) => pure (.literal value,← take [.comma] ts)
    | none =>
      let (name,ts) ← binding ts
      pure (.reference name,← take [.comma] ts)

def verify (ts : Tokens) : Option (Statement × Tokens) := do
  let (owner,ts) ← term (← take [.word "verifyProperty",.lp] ts)
  let (k,ts) ← property (← take [.comma] ts)
  let (value,ts) ← expectation (← take [.comma,.lc] ts)
  let (e,ts) ← boolToken (← take [.word "enumerable",.colon] ts)
  let (w,ts) ← boolToken (← take [.comma,.word "writable",.colon] ts)
  let (c,ts) ← boolToken (← take [.comma,.word "configurable",.colon] ts)
  let ts := (take [.comma] ts).getD ts
  let ts ← finish (← take [.rc,.rp] ts)
  match value with
  | .omitted => pure (.ordinary (.verify owner k (.descriptor none w e c)),ts)
  | .literal d => pure (.ordinary (.verify owner k (.descriptor (some d) w e c)),ts)
  | .reference other =>
    let .binding x := owner | none
    pure (.verifyBinding x other k w e c,ts)

def throwsCheck (ts : Tokens) : Option (Command × Tokens) := do
  let ts ← take [.dot,.word "throws",.lp,.word "TypeError",.comma,
    .word "function",.lp,.rp,.lc] ts
  let (construct,ts) ← match take [.word "new"] ts with
    | some ts => pure (true,ts)
    | none => pure (false,ts)
  let (name,ts) ← binding ts
  guard (name != ctor)
  let ts ← take [.rc] (← finish (← take [.lp,.rp] ts))
  let trial := if construct then Trial.construct name [] none else Trial.noncallable name
  pure (.throws trial,← endAssertion ts)

def assertion (ts : Tokens) : Option (Command × Tokens) := do
  match take [.lp] ts with
  | some ts =>
    let (e,ts) ← term ts
    pure (.truth e,← endAssertion ts)
  | none =>
    match take [.dot,.word "sameValue",.lp] ts with
    | some ts =>
      let (a,ts) ← term ts
      let (b,ts) ← term (← take [.comma] ts)
      pure (.same a b,← endAssertion ts)
    | none => throwsCheck ts

def statement (ts : Tokens) : Option (Statement × Tokens) := do
  if let some rest := asyncPrefix ts then
    let (name,rest) ← binding rest
    guard (name != ctor)
    return (.ordinary (.define name true .empty),← take [.lp,.rp,.lc,.rc] rest)
  if let some rest := take [.word "assert"] ts then
    let (command,rest) ← assertion rest
    return (.ordinary command,rest)
  if (take [.word "verifyProperty"] ts).isSome then return ← verify ts
  let (kind,ts) ← word ts
  guard (kind == "var" || kind == "const")
  let (name,ts) ← binding ts
  let ts ← take [.eq] ts
  let (expr,ts) ← if name = ctor then constructorBinding ts else term ts
  pure (.ordinary (.declare name expr),← finish ts)

def receiver (ts : Tokens) : Option (Input × Tokens) := do
  if let some rest := take [.lc,.rc] ts then return (.freshObject,rest)
  if let some rest := take [.word "Symbol",.lp,.rp] ts then return (.freshSymbol,rest)
  let (d,ts) ← literal ts
  pure (.plain d,ts)

def array : Nat → Reader (List Input)
  | _,⟨.rb,_⟩ :: ts => some ([],ts)
  | 0,_ => none
  | fuel+1,ts => do
    let (x,ts) ← receiver ts
    match take [.comma] ts with
    | some ts =>
      let (items,ts) ← array fuel ts
      pure (x :: items,ts)
    | none => pure ([x],← take [.rb] ts)

def loop (ts : Tokens) : Option (List Input) := do
  let (items,ts) ← array 32 (← take [.eq,.lb] ts)
  guard (!items.isEmpty)
  let ts ← take [.word "for",.lp,.word "const",.word "thisValue",.word "of",
    .word "thisValues",.rp,.lc,.word "assert",.dot,.word "sameValue",.lp,
    .word loopBinding,.dot,.word "call",.lp,.word "thisValue",.rp,
    .comma,.word "thisValue"] (← finish ts)
  let [] ← take [.rc] (← endAssertion ts) | none
  pure items

def remaining : Nat → Tokens → Option Program
  | _,[] => some ⟨[],none⟩
  | 0,_ => none
  | fuel+1,ts => do
    match take [.word "const",.word "thisValues"] ts with
    | some ts => pure ⟨[],some (← loop ts)⟩
    | none =>
      let (s,ts) ← statement ts
      let p ← remaining fuel ts
      pure {p with body := s :: p.body}

def parse (ts : Tokens) := remaining 48 ts

end JsProof.Test262.AsyncMeta
