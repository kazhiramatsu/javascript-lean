import Test262SortOps
import Test262ArrayBlocks

/-! Closed sort scripts. Explicit .call requests retain the method
holder separately from the eventual receiver. The local name allowlist
does not contain any of the intrinsic names used by this reader. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.SortScripts
open Objects ArraySort

abbrev lexAll := ArrayBlocks.lexAll

def localName (s : String) : Bool :=
  SearchScripts.localName s || ["numericCompare","reverseNumericCompare","myComparefn",
    "sorted","zero","zeroReversed","oneReversed","copy","other","input","out"].contains s

structure Call where
  method : Method
  holder : Input
  explicit : Option Input
  args : List Input
  deriving Lean.ToExpr

inductive Expr where
  | input (v : Input)
  | invoke (call : Call)
  | instanceOf (call : Call) (kind : CallbackScripts.Instance)
  | own (id : String) (k : Key)
  | member (id : String) (k : Key)
  | frozen (v : Input)
  deriving Lean.ToExpr

structure Hook where
  before : List Mutation
  result : Return
  after : Option (List Mutation × Option Fault)
  deriving Lean.ToExpr

inductive Binding where
  | declare | fixed | update
  deriving DecidableEq, Lean.ToExpr

inductive Statement where
  | bind (mode : Binding) (id : String) (expr : Expr)
  | comparator (id : String) (descending : Option Bool)
  | write (base : Term) (k : Property) (value : Input)
  | remove (base : Term) (k : Property)
  | borrow (base : Term) (m : Method)
  | accessor (base : Term) (k : Key) (hook : Hook)
  | skip (call : Call)
  | strict (a b : Expr)
  | same (neg : Bool) (a b : Expr)
  | matches (a b : Expr)
  | truth (expr : Expr)
  | throws (expected : Fault) (call : Call)
  deriving Lean.ToExpr

namespace Parser
abbrev Reader := SearchScripts.Parser.Reader
abbrev Tokens := SearchScripts.Parser.Tokens

def method : String → Option Method
  | "sort" => some .sort
  | "toSorted" => some .toSorted
  | _ => none

def property : Reader Property
  | .dot :: .word "foo" :: tail => some (.key field,tail)
  | xs => SearchScripts.Parser.property xs

def literalKey : Reader Key
  | .word _ :: _ => none
  | xs => SearchScripts.Parser.key xs

def term : Reader Term
  | .word "void" :: .decimal 0 :: tail => some (.scalar (.constant .undef),tail)
  | .word id :: xs => if localName id then some (.name id,xs)
    else SearchScripts.Parser.term (.word id :: xs)
  | xs => SearchScripts.Parser.term xs

private def slots : Nat → Reader (List (Option Term))
  | _,.rb :: xs => some ([],xs)
  | 0,_ => none
  | n+1,.comma :: xs => do
    let (tail,after) ← slots n xs
    return (none :: tail,after)
  | n+1,xs => do
    let (item,tail) ← term xs
    match tail with
    | .rb :: rest => return ([some item],rest)
    | .comma :: rest => do
      let (more,after) ← slots n rest
      return (some item :: more,after)
    | _ => none

def input : Reader Input
  | .lb :: xs => do
    let (items,rest) ← slots xs.length xs
    guard (items.length ≤ Arrays.maxLength)
    return (.array items,rest)
  | .word id :: xs => do
    if localName id then
      if let some (k,tail) := property xs then return (.read (.name id) k,tail)
      return (.basic (.name id),xs)
    SearchScripts.Parser.input (.word id :: xs)
  | xs => SearchScripts.Parser.input xs

private def suffixCall (holder : Input) (m : Method) : Reader Call
  | .lp :: xs => do
    let (args,rest) ← SearchScripts.Parser.args input xs.length xs
    return (⟨m,holder,none,args⟩,rest)
  | .dot :: .word "call" :: .lp :: xs => do
    let (receiver :: args,rest) ← SearchScripts.Parser.args input xs.length xs | none
    return (⟨m,holder,some receiver,args⟩,rest)
  | _ => none

private def instanceKind : String → Option CallbackScripts.Instance
  | "Array" => some .array
  | "Object" => some .object
  | "Boolean" => some .boolean
  | "String" => some .string
  | "Number" => some .number
  | _ => none

def expr : Reader Expr
  | .word "Object" :: .dot :: .word "freeze" :: .lp :: xs => do
    let (v,.rp :: tail) ← input xs | none
    return (.frozen v,tail)
  | .word id :: .dot :: .word "hasOwnProperty" :: .lp :: xs => do
    guard (localName id)
    let (k,.rp :: tail) ← literalKey xs | none
    return (.own id k,tail)
  | xs => do
    if let some (k,.word "in" :: .word id :: rest) := literalKey xs then
      guard (localName id)
      return (.member id k,rest)
    let (v,tail) ← input xs
    match tail with
    | .dot :: .word id :: rest => do
      let (call,ending) ← suffixCall v (← method id) rest
      if let .word "instanceof" :: .word ctor :: more := ending then
        return (.instanceOf call (← instanceKind ctor),more)
      return (.invoke call,ending)
    | _ => return (.input v,tail)

end Parser
end JsProof.Test262.SortScripts


/-! Only a getter and an optional matching setter are admitted. Indexed
changes may target a different array. Setter parameter v is always a
local binding and is not in localName. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.SortScripts.Parser
open Objects

private def mutation : Reader Mutation
  | .word id :: .dot :: .word "push" :: .lp :: xs => do
    guard (localName id)
    let (v,.rp :: .semi :: tail) ← term xs | none
    return (.push id v,tail)
  | .word id :: .dot :: .word "pop" :: .lp :: .rp :: .semi :: tail => do
    guard (localName id)
    return (.pop id,tail)
  | .word id :: .dot :: .word "length" :: .gt :: .word source :: .dot :: .word "length" ::
      .sign neg :: .decimal n :: .semi :: tail => do
    guard (localName id && source == id && decide (n ≤ Arrays.maxLength))
    return (.resize id neg n,tail)
  | .word "delete" :: .word id :: xs => do
    guard (localName id)
    let (.key k,.semi :: tail) ← SearchScripts.Parser.property xs | none
    return (.remove id k,tail)
  | .word id :: xs => do
    guard (localName id)
    let (.key k,.gt :: rest) ← SearchScripts.Parser.property xs | none
    let (v,.semi :: tail) ← term rest | none
    if k = Assign.lengthKey then
      let .scalar (.constant (.whole false n)) := v | none
      guard (n ≤ Arrays.maxLength)
    return (.put id k v,tail)
  | _ => none

private def effects : Nat → Reader (List Mutation)
  | 0,_ => none
  | n+1,xs => do
    if let some (op,tail) := mutation xs then
      let (more,rest) ← effects n tail
      return (op :: more,rest)
    return ([],xs)

private def failure : Reader Fault
  | .word "throw" :: .word "new" :: .word ctor :: .lp :: .rp :: .semi :: .rc :: tail
  | .word "throw" :: .word "new" :: .word ctor :: .lp :: .text _ :: .rp :: .semi :: .rc :: tail =>
    do return (← SearchEffects.Parser.errorKind ctor,tail)
  | _ => none

private def result : Reader Return
  | .word "return" :: .word "this" :: .dot :: .word "foo" :: .semi :: .rc :: tail =>
    some (.field,tail)
  | .word "return" :: xs => do
    let (v,.semi :: .rc :: tail) ← term xs | none
    return (.value v,tail)
  | xs => do
    let (e,tail) ← failure xs
    return (.fail e,tail)

private def setter : Reader (Option (List Mutation × Option Fault))
  | .comma :: .word "set" :: .lp :: .word "v" :: .rp :: .lc :: xs => do
    let (ops,tail) ← effects xs.length xs
    if let .word "this" :: .dot :: .word "foo" :: .gt :: .word "v" :: .semi :: .rc :: rest := tail then
      return (some (ops,none),rest)
    let (e,rest) ← failure tail
    return (some (ops,some e),rest)
  | xs => some (none,xs)

def accessor : Reader Statement
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: xs => do
    let (base,.comma :: rest) ← term xs | none
    guard (SearchScripts.Parser.storage base)
    let (k,.comma :: .lc :: .word "get" :: .lp :: .rp :: .lc :: more) ← literalKey rest | none
    let (before,body) ← effects more.length more
    let (finish,tail) ← result body
    let (after,endings) ← setter tail
    match endings with
    | .rc :: .rp :: .semi :: endTokens | .comma :: .rc :: .rp :: .semi :: endTokens =>
      return (.accessor base k ⟨before,finish,after⟩,endTokens)
    | _ => none
  | _ => none

end JsProof.Test262.SortScripts.Parser


/-! Parse every top-level statement. Duplicate var declarations are
allowed. A fixed binding, including a named difference comparator, may
neither be redeclared nor assigned to. Early uses of any missing binding
are refused, including hoisted functions used before their declaration. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000

namespace JsProof.Test262.SortScripts
open Objects

namespace Parser

private def diagnostic : Reader Expr
  | .lp :: xs => do
    let (value,.rp :: tail) ← expr xs | none
    return (value,tail)
  | xs => expr xs

private def closeBlock : Tokens → Option Tokens
  | .rp :: .semi :: .rc :: tail | .rp :: .rc :: tail => some tail
  | _ => none

private def legacy (xs : Tokens) : Option (Statement × Tokens) := do
  let (a,.equal true true :: rest) ← expr xs | none
  let (b,.rp :: .lc :: .word "throw" :: .word "new" :: .word "Test262Error" :: .lp ::
    .text _ :: more) ← expr rest | none
  if let some tail := closeBlock more then return (.strict a b,tail)
  let .sign false :: extras := more | none
  let (_,after) ← diagnostic extras
  return (.strict a b,← closeBlock after)

private def endTest : Tokens → Option Tokens
  | [.rp] | [.comma,.text _,.rp] => some []
  | .rp :: .semi :: tail | .comma :: .text _ :: .rp :: .semi :: tail => some tail
  | _ => none

private def assertion : Reader Statement
  | .lp :: xs => do
    let (test,tail) ← expr xs
    return (.truth test,← endTest tail)
  | .dot :: .word "throws" :: .lp :: .word ctor :: .comma :: .word "function" ::
      .lp :: .rp :: .lc :: xs => do
    let (.invoke c,.semi :: .rc :: tail) ← expr xs | none
    return (.throws (← SearchEffects.Parser.errorKind ctor) c,← endTest tail)
  | .dot :: .word which :: .lp :: xs => do
    guard (which == "sameValue" || which == "notSameValue" || which == "compareArray")
    let (a,.comma :: tail) ← expr xs | none
    let (b,more) ← expr tail
    let statement := if which = "compareArray" then Statement.matches a b
      else Statement.same (which == "notSameValue") a b
    return (statement,← endTest more)
  | _ => none

private def write (xs : Tokens) : Option (Statement × Tokens) := do
  let (base,rest) ← term xs
  guard (SearchScripts.Parser.storage base)
  if let .dot :: .word dst :: .gt :: .word "Array" :: .dot ::
      .word "prototype" :: .dot :: .word src :: .semi :: tail := rest then
    guard (src = dst)
    return (.borrow base (← method src),tail)
  let (k,.gt :: tail) ← property rest | none
  let (v,.semi :: more) ← input tail | none
  return (.write base k v,more)

private def functionDecl : Reader Statement
  | .word id :: .lp :: .word x :: .comma :: .word y :: .rp :: .lc ::
      .word "return" :: .word a :: .sign true :: .word b :: .semi :: .rc :: tail => do
    guard (localName id && localName x && localName y && x != y)
    guard ((a == x && b == y) || (a == y && b == x))
    return (.comparator id (some (a == y)),tail)
  | _ => none

-- The formal arguments are distinct bindings and undefined is unshadowed.
private def tieBody : Reader Unit
  | .lp :: .word "x" :: .comma :: .word "y" :: .rp :: .lc ::
    .word "if" :: .lp :: .word "x" :: .equal true false :: .word "undefined" ::
    .rp :: .word "return" :: .sign true :: .decimal 1 :: .semi ::
    .word "if" :: .lp :: .word "y" :: .equal true false :: .word "undefined" ::
    .rp :: .word "return" :: .decimal 1 :: .semi ::
    .word "return" :: .decimal 0 :: .semi :: .rc :: .semi :: tail => some ((),tail)
  | _ => none

def statement : Reader Statement
  | .word "assert" :: xs => assertion xs
  | .word "if" :: .lp :: xs => legacy xs
  | .word "function" :: xs => functionDecl xs
  | .word "var" :: .word id :: .gt :: .word "function" :: xs => do
    guard (localName id)
    let (_,tail) ← tieBody xs
    return (.comparator id none,tail)
  | .word "delete" :: xs => do
    let (base,rest) ← term xs
    guard (SearchScripts.Parser.storage base)
    let (k,.semi :: tail) ← property rest | none
    return (.remove base k,tail)
  | .word decl :: .word id :: .gt :: xs => do
    guard ((decl == "var" || decl == "const") && localName id)
    let (value,.semi :: tail) ← expr xs | none
    let kind := if decl = "var" then Binding.declare else Binding.fixed
    return (.bind kind id value,tail)
  | .word id :: .gt :: xs => do
    guard (localName id)
    let (value,.semi :: tail) ← expr xs | none
    return (.bind .update id value,tail)
  | .lc :: _ => none
  | xs => do
    if let some found := accessor xs then return found
    if let some found := write xs then return found
    let (.invoke call,.semi :: tail) ← expr xs | none
    return (.skip call,tail)

def statements : Nat → Tokens → Option (List Statement)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,xs => do
    let (s,tail) ← statement xs
    return s :: (← statements fuel tail)

def kinds : Lex.Tokens → Tokens
  | [] => []
  | ⟨.word "return",_,_⟩ :: ⟨.decimal 0,_,_⟩ :: ⟨.semi,_,_⟩ ::
      ⟨.rc,_,_⟩ :: ⟨.word "var",_,true⟩ :: ts =>
    .word "return" :: .decimal 0 :: .semi :: .rc :: .semi :: .word "var" :: kinds ts
  | t :: ts => t.kind :: kinds ts

end Parser

theorem setter_name : localName "v" = false := rfl

def disjoint (seen : List (String × Bool)) : List Statement → Bool
  | [] => true
  | s :: rest =>
    let next := match s with
      | .comparator id _ | .bind .fixed id _ => some (id,true)
      | .bind .declare id _ | .bind .update id _ => some (id,false)
      | _ => none
    match next with
    | none => disjoint seen rest
    | some (id,fixed) =>
      !seen.any (fun (prior,locked) => prior == id && (locked || fixed)) &&
        disjoint ((id,fixed) :: seen) rest

def parse (ts : Lex.Tokens) : Option (List Statement) := do
  let ss ← Parser.statements ts.length (Parser.kinds ts)
  if disjoint [] ss then some ss else none

theorem distinct_bindings {ts : Lex.Tokens} {ss : List Statement}
    (source : parse ts = some ss) : disjoint [] ss = true := by
  obtain ⟨_,_,done⟩ := Assign.bind_some_iff.mp source
  split at done
  · next valid => cases done; exact valid
  · cases done

end JsProof.Test262.SortScripts
