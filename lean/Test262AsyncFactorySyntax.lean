import Test262AsyncFactoryProgram

/-!
Reuse the established term and assertion parser. The instruction
filter never delegates dynamic construction, object literals or
synchronous generator bodies to the shared evaluator. Async declarations
are a prefix, so no statement can run before a later hoisted function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncFactory
open GeneratorMeta (Tokens Kind Reader Command Term key tag Probe)
open GeneratorMeta.Read (take word name datum finish label close readTerm)
open Values (Datum Text)

def locals : List String :=
  ["foo","l0","l1","l2","AsyncFunction","AsyncFunctionPrototype","AFP","instance","fn"]

def property (k : Objects.Key) : Bool :=
  k == key "prototype" || k == key "length" || k == key "name" || k == tag

def gettable (k : Objects.Key) : Bool :=
  property k || k == key "constructor" || k == key "x"

def readable : Term → Bool
  | .datum _ | .functionCtor => true
  | .binding x => locals.contains x
  | .field t k => gettable k && readable t
  | .inspect .kind t | .inspect .prototype t | .inspect .negate t => readable t
  | .has _ (.binding x) k => locals.contains x && property k
  | .instanceOf (.binding x) .functionCtor => locals.contains x
  | _ => false

def compileCommand : Command → Option Instruction
  | .declare "fn" (.datum .undef) => some (.core (.declare "fn" (.datum .undef)))
  | .declare "instance" (.call (.binding "AsyncFunction") args) =>
    some (.change (.build (.define "instance") .call args))
  | .assign "fn" (.call (.binding "AsyncFunction") args) =>
    some (.change (.build (.assign "fn") .call args))
  | .assign "fn" (.construct "AsyncFunction" args) =>
    some (.change (.build (.assign "fn") .construct args))
  | .declare x rhs => do
    guard ((x == "AFP" || x == "AsyncFunction") && readable rhs)
    match x,rhs with
    | "AFP",.field (.binding "AsyncFunction") k =>
      guard (k = key "prototype")
    | "AsyncFunction",.field (.binding "foo") k
    | "AsyncFunction",.field (.inspect .prototype (.binding "foo")) k =>
      guard (k = key "constructor")
    | _,_ => none
    pure (.core (.declare x rhs))
  | .same (.field (.binding "foo") k) (.datum .undef) => do
    guard (k = key "prototype")
    pure (.query (.missing "foo"))
  | .same x y => do guard (readable x && readable y); pure (.core (.same x y))
  | .truth x => do guard (readable x); pure (.core (.truth x))
  | .verify (.binding x) k q => do
    guard (locals.contains x && property k)
    pure (.core (.verify (.binding x) k q))
  | .throws (.construct x [] none) => do
    guard (locals.contains x)
    pure (.core (.throws (.construct x [] none)))
  | .throws (.noncallable x) => do
    guard (locals.contains x)
    pure (.core (.throws (.noncallable x)))
  | _ => none

def tight : Tokens → Option Tokens
  | t::ts => if t.line then none else some (t::ts)
  | [] => none

def asyncHead (ts : Tokens) : Option Tokens := do
  take [.word "function"] (← tight (← take [.word "async"] ts))

def anonymous (ts : Tokens) : Option Tokens := do
  take [.lp,.rp,.lc,.rc] (← asyncHead ts)

def declaration (ts : Tokens) : Option (Instruction × Tokens) := do
  let (x,ts) ← name (← asyncHead ts)
  guard (["foo","l0","l1","l2"].contains x)
  let ts ← take [.lp] ts
  let (args,ts) ← if let some t := take [.rp] ts then pure ([],t)
    else if let some t := take [.word "a",.rp] ts then pure (["a"],t)
    else do pure (["a","b"],← take [.word "a",.comma,.word "b",.rp] ts)
  let ts ← take [.lc,.rc] ts
  pure (.change (.define x args),(take [.semi] ts).getD ts)

def viaLiteral (ts : Tokens) : Option (Instruction × Tokens) := do
  let ts ← take [.word "var",.word "AsyncFunction",.eq] ts
  let ts ← asyncHead ts
  let (hint,ts) := match take [.word "foo"] ts with
    | some t => ("foo",t)
    | none => ("",ts)
  let ts ← take [.lp,.rp,.lc,.rc,.dot,.word "constructor"] ts
  pure (.change (.viaLiteral hint),← finish ts)

def proto (ts : Tokens) : Option (Instruction × Tokens) := do
  let ts ← take [.word "var",.word "AsyncFunctionPrototype",.eq,.word "Object",
    .dot,.word "getPrototypeOf",.lp] ts
  pure (.change .viaPrototype,← finish (← take [.rp] (← anonymous ts)))

def extension (ts : Tokens) : Option (Instruction × Tokens) := do
  let ts ← take [.word "AsyncFunction"] ts
  let via := take [.dot,.word "prototype"] ts
  let (v,ts) ← datum (← take [.dot,.word "x",.eq] (via.getD ts))
  pure (.change (.extend via.isSome v),← finish ts)

def verifyFixed (ts : Tokens) : Option (Instruction × Tokens) := do
  let ts ← take [.word "verifyNotConfigurable",.lp,.word "AsyncFunction",.comma,
    .str ((bytes "prototype").map Char.toNat),.rp] ts
  pure (.query .fixed,← finish ts)

/-- Permit the pinned ASI case only between the assertion call and
    the verifyProperty identifier that starts the next statement. -/
def beforeProbe (ts : Tokens) : Option (Instruction × Tokens) := do
  let ts ← take [.word "assert",.dot,.word "sameValue",.lp] ts
  let (x,ts) ← readTerm ts
  let (y,ts) ← readTerm (← take [.comma] ts)
  let ts ← label ts
  let ⟨.word "verifyProperty",true⟩::_ := ts | none
  pure (← compileCommand (.same x y),ts)

def shared (ts : Tokens) : Option (Instruction × Tokens) := do
  let (cmd,ts) ← GeneratorMeta.Read.statement ts
  pure (← compileCommand cmd,ts)

def instruction (ts : Tokens) : Option (Instruction × Tokens) :=
  viaLiteral ts <|> proto ts <|> extension ts <|> verifyFixed ts <|>
    shared ts <|> beforeProbe ts

def commands : Nat → Bool → Tokens → Option (List Instruction)
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,decls,ts => do
    if decls then
      if let some (decl,t) := declaration ts then
        let ds ← commands n true t
        pure (decl :: ds)
      else
        let (op,t) ← instruction ts
        pure (op :: (← commands n false t))
    else
      let (op,t) ← instruction ts
      pure (op :: (← commands n false t))

end JsProof.Test262.AsyncFactory
