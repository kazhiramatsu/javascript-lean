import Test262ModuleLocalSyntax

/-!
The Module goal is always strict. No directive is inserted. Require
complete statements with explicit semicolons, including export lists.
An exporter may precede a declaration, so validate all exports together.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleLocal
open Values
namespace Read
open Classes (word eat literal)

def take : List Classes.Kind → Tokens → Option Tokens
  | [], ts => some ts
  | k :: ks,ts => do take ks (← eat k ts)

def name (ts : Tokens) : Option (String × Tokens) := do
  let (x,ts) ← word ts
  guard (nameAllowed x)
  return (x,ts)

def atom (ts : Tokens) : Option (Expr × Tokens) := do
  if let some (v,rest) := literal ts then return (.literal v,rest)
  if let some rest := eat (.word "this") ts then return (.receiver,rest)
  if let some rest := eat (.word "globalThis") ts then
    if let some tail := take [.dot,.word "__proto__"] rest then return (.inherited,tail)
    return (.global,rest)
  if let some rest := take [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "globalThis",.rp] ts then
    return (.parent,rest)
  if let some rest := take [.word "Object",.dot,.word "hasOwn",.lp,.word "globalThis",.comma] ts then
    let ⟨.text units,_⟩::rest := rest | none
    let x := String.ofList (units.map Char.ofNat)
    guard (nameAllowed x && decide (key x = Objects.Key.string units))
    return (.hasOwn x,← eat .rp rest)
  let (x,ts) ← name ts
  return (.binding x,ts)

def assertion (ts : Tokens) : Option (Stmt × Tokens) := do
  let (method,ts) ← word (← eat .dot ts)
  guard (method == "sameValue" || method == "notSameValue")
  let (x,ts) ← atom (← eat .lp ts)
  let (y,ts) ← atom (← eat .comma ts)
  let ts ← match ts with
    | ⟨.comma,_⟩::⟨.text _,_⟩::rest => some rest
    | _ => some ts
  return (.observe (method == "sameValue") x y,← take [.rp,.semi] ts)

def kind : String → Option Objects.TopLevel.Kind
  | "var" => some .variable
  | "let" => some .mutable
  | "const" => some .constant
  | _ => none

def declaration (kw : String) (ts : Tokens) (exported : Bool) :
    Option (List Stmt × Tokens) := do
  let k ← kind kw
  let (x,ts) ← name ts
  let (value,ts) ← if let some rest := eat .assign ts then do
      let (v,tail) ← atom rest
      pure (some v,tail)
    else do
      guard (k ≠ .constant)
      pure (none,ts)
  let out : List Stmt := if exported then [.publish x x] else []
  return (.declare k x value :: out,← eat .semi ts)

def publish (ts : Tokens) : Option (List Stmt × Tokens) := do
  if let some rest := eat .lc ts then
    if let some tail := take [.rc,.semi] rest then return ([.empty],tail)
    let (x,rest) ← name rest
    let (y,rest) ← if let some more := eat (.word "as") rest then word more else some (x,rest)
    return ([.publish x y],← take [.rc,.semi] rest)
  let (kw,ts) ← word ts
  declaration kw ts true

def item (ts : Tokens) : Option (List Stmt × Tokens) := do
  if let some rest := eat .semi ts then return ([.empty],rest)
  let (kw,ts) ← word ts
  if kw == "export" then return ← publish ts
  if kw == "assert" then
    let (s,ts) ← assertion ts
    return ([s],ts)
  if (kind kw).isSome then return ← declaration kw ts false
  guard (nameAllowed kw)
  let (v,ts) ← atom (← eat .assign ts)
  return ([.update kw v],← eat .semi ts)

def read : Nat → Tokens → Option Program
  | _, [] => some []
  | 0, _ => none
  | n+1,ts => do
    let (ss,tail) ← item ts
    return ss ++ (← read n tail)

end Read

def parse (ts : Tokens) : Option Program := do
  let ss ← Read.read ts.length ts
  guard (!ss.isEmpty && declared ss)
  return ss

end JsProof.Test262.ModuleLocal
