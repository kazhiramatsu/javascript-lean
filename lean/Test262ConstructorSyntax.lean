import Test262Arrow

/-! Complete, closed constructor assertions. Only named intrinsic paths and
a short list of explicit receiver initializers and argument expressions
are supported. Dynamic property names and arbitrary calls are declined. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Constructors
open Values

abbrev Tokens := Arrow.Tokens

structure Path where
  root : String
  rest : List String
  deriving Repr, Lean.ToExpr

def Path.names (p : Path) := p.root :: p.rest

inductive Callback where
  | arrow | function
  deriving Repr, Lean.ToExpr

inductive Argument where
  | literal (x : Literal)
  | object | array | one | rawArray
  | arrow | function | globalFunction | freshSymbol
  | sharedView
  deriving Repr, Lean.ToExpr

-- Each of these closed initializers is parsed in full. There is no
-- substitution of an arbitrary instance or expression from a test path.
inductive Initializer where
  | dateNow | view16 | map | set | weakMap | weakSet | pendingPromise
  | regexpEmpty | symbol | oneBigInt | weakReference | registry
  | buffer0 | buffer8 | shared1 | shared8
  | alias (member : Path)
  deriving Repr, Lean.ToExpr

structure Binding where
  global : Bool
  name : String
  init : Initializer
  deriving Repr, Lean.ToExpr

structure Attempt where
  setup : Option Binding
  callback : Callback
  target : Path
  arguments : List Argument
  message : Option Text
  deriving Repr, Lean.ToExpr

inductive Probe where
  | sameValue | negated
  deriving Repr, Lean.ToExpr

inductive Statement where
  | probe (form : Probe) (target : Path) (message : Option Text)
  | attempt (invocation : Attempt)
  deriving Repr, Lean.ToExpr

private abbrev Input := List Source.Kind
private abbrev Parser (α : Type) := Input → Option (α × Input)

private def member : Parser Path
  | .word root :: .dot :: .word "prototype" :: .dot :: .word key :: rest =>
    some (⟨root,["prototype",key]⟩,rest)
  | .word root :: .dot :: .word key :: rest => some (⟨root,[key]⟩,rest)
  | .word name :: rest => some (⟨name,[]⟩,rest)
  | _ => none

-- The question token stands for an adjacent arrow in Arrow.lexAll.
private def callback : Parser Callback
  | .lp :: .rp :: .question :: .lc :: rest => some (.arrow,rest)
  | .word "function" :: .lp :: .rp :: .lc :: rest => some (.function,rest)
  | _ => none

private def arg : Parser Argument
  | .word "undefined" :: rest => some (.literal .undef,rest)
  | .word "null" :: rest => some (.literal .null,rest)
  | .word "false" :: rest => some (.literal (.flag false),rest)
  | .word "true" :: rest => some (.literal (.flag true),rest)
  | .text s :: rest => some (.literal (.text s),rest)
  | .bigint n :: rest => some (.literal (.big n),rest)
  | .decimal n :: rest =>
    if n ≤ 2^53 then some (.literal (.number false n),rest) else none
  | .lc :: .rc :: rest => some (.object,rest)
  | .lb :: .rb :: rest => some (.array,rest)
  | .lb :: .decimal 1 :: .rb :: rest => some (.one,rest)
  | .lc :: .word "raw" :: .colon :: .lb :: .rb :: .rc :: rest => some (.rawArray,rest)
  | .lp :: .rp :: .question :: .lc :: .rc :: rest => some (.arrow,rest)
  | .word "function" :: .lp :: .rp :: .lc :: .rc :: rest => some (.function,rest)
  | .word "Function" :: rest => some (.globalFunction,rest)
  | .word "Symbol" :: .lp :: .rp :: rest => some (.freshSymbol,rest)
  | .word "new" :: .word "Int32Array" :: .lp ::
      .word "new" :: .word "SharedArrayBuffer" :: .lp ::
      .word "Int32Array" :: .dot :: .word "BYTES_PER_ELEMENT" :: .rp :: .rp :: rest =>
    some (.sharedView,rest)
  | _ => none

private def args : Nat → Parser (List Argument)
  | 0, _ => none
  | _+1, .rp :: rest => some ([],rest)
  | n+1, ts => do
    let (first,rest) ← arg ts
    match rest with
    | .rp :: tail => return ([first],tail)
    | .comma :: tail =>
      let (more,tail) ← args n tail
      return (first :: more,tail)
    | _ => none

private def newArgs : Parser (List Argument)
  | .semi :: rest => some ([],rest)
  | .lp :: ts => do
    let (xs,.semi :: rest) ← args ts.length ts | none
    return (xs,rest)
  | _ => none

private def seed : Parser Initializer
  | .bigint 1 :: rest => some (.oneBigInt,rest)
  | .word "Symbol" :: .lp :: .rp :: rest => some (.symbol,rest)
  | .word "new" :: .word "Date" :: .lp :: .word "Date" :: .dot ::
      .word "now" :: .lp :: .rp :: .rp :: rest => some (.dateNow,rest)
  | .word "new" :: .word "DataView" :: .lp :: .word "new" :: .word "ArrayBuffer" ::
      .lp :: .decimal 16 :: .rp :: .rp :: rest => some (.view16,rest)
  | .word "new" :: .word "Map" :: .lp :: .rp :: rest => some (.map,rest)
  | .word "new" :: .word "Set" :: .lp :: .lb :: .rb :: .rp :: rest => some (.set,rest)
  | .word "new" :: .word "WeakMap" :: .lp :: .rp :: rest => some (.weakMap,rest)
  | .word "new" :: .word "WeakSet" :: .lp :: .rp :: rest => some (.weakSet,rest)
  | .word "new" :: .word "Promise" :: .lp ::
      .lp :: .rp :: .question :: .lc :: .rc :: .rp :: rest => some (.pendingPromise,rest)
  | .word "new" :: .word "RegExp" :: .lp :: .text [] :: .rp :: rest => some (.regexpEmpty,rest)
  | .word "new" :: .word "WeakRef" :: .lp :: .lc :: .rc :: .rp :: rest =>
    some (.weakReference,rest)
  | .word "new" :: .word "FinalizationRegistry" :: .lp ::
      .lp :: .rp :: .question :: .lc :: .rc :: .rp :: rest => some (.registry,rest)
  | .word "new" :: .word "ArrayBuffer" :: .lp :: .rp :: rest => some (.buffer0,rest)
  | .word "new" :: .word "ArrayBuffer" :: .lp :: .decimal 8 :: .rp :: rest =>
    some (.buffer8,rest)
  | .word "new" :: .word "SharedArrayBuffer" :: .lp :: .decimal 1 :: .rp :: rest =>
    some (.shared1,rest)
  | .word "new" :: .word "SharedArrayBuffer" :: .lp :: .decimal 8 :: .rp :: rest =>
    some (.shared8,rest)
  | ts => do
    let (path,rest) ← member ts
    return (.alias path,rest)
-- These fresh local names cannot shadow any global used in the closed
-- argument and initializer expressions. A global var is admitted only
-- before the last assertion, and only under the names below.
private def allowed (global : Bool) (name : String) : Bool :=
  if global then ["arrayBuffer","call","toString"].contains name
  else ["ab","date","dv","fr","m","n","p","re","s","sab","symbol","wm","wr","ws"].contains name

private def binding (global : Bool) (name : String) (ts : Input) :
    Option (Binding × Input) := do
  guard (allowed global name)
  let (init,.semi :: rest) ← seed ts | none
  return (⟨global,name,init⟩,rest)

private def endCall : Parser (Option Text)
  | .rp :: .semi :: rest => some (none,rest)
  | .comma :: .text msg :: .rp :: .semi :: rest => some (some msg,rest)
  | _ => none

private def probe : Parser Statement
  | .word "assert" :: .dot :: .word "sameValue" :: .lp ::
      .word "isConstructor" :: .lp :: ts => do
    let (p,.rp :: .comma :: .word "false" :: tail) ← member ts | none
    let (msg,rest) ← endCall tail
    return (.probe .sameValue p msg,rest)
  | .word "assert" :: .lp :: .bang :: .word "isConstructor" :: .lp :: ts => do
    let (p,.rp :: tail) ← member ts | none
    let (msg,rest) ← endCall tail
    return (.probe .negated p msg,rest)
  | _ => none

private def globalSetup : Parser (Option Binding)
  | .word "var" :: .word name :: .gt :: ts => do
    let (decl,tail) ← binding true name ts
    return (some decl,tail)
  | ts => some (none,ts)

private def localSetup (global : Option Binding) : Parser (Option Binding)
  | .word "let" :: .word name :: .gt :: ts => do
    guard global.isNone
    let (decl,tail) ← binding false name ts
    return (some decl,tail)
  | ts => some (global,ts)

private def attempt (ts : Input) : Option (Statement × Input) := do
  let (global,.word "assert" :: .dot :: .word "throws" :: .lp ::
    .word "TypeError" :: .comma :: ts) ← globalSetup ts | none
  let (form,ts) ← callback ts
  let (setup,.word "new" :: ts) ← localSetup global ts | none
  let (p,ts) ← member ts
  let (arguments,.rc :: tail) ← newArgs ts | none
  let (msg,rest) ← endCall tail
  guard (global.isNone || rest.isEmpty)
  return (.attempt ⟨setup,form,p,arguments,msg⟩,rest)

private def attempts : Nat → Input → Option (List Statement)
  | _, [] => some []
  | 0, _ :: _ => none
  | n+1, ts => do
    let (next,rest) ← attempt ts
    return next :: (← attempts n rest)

def parse (ts : Tokens) : Option (List Statement) := do
  let (first,rest) ← probe (ts.map Source.Token.kind)
  guard (!rest.isEmpty)
  return first :: (← attempts rest.length rest)

end JsProof.Test262.Constructors
