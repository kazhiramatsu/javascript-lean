import Test262ConcatRealm
import Test262ArrayLines

/-! Closed syntax for borrowed concat calls, sparse literals, ordinary
records, well-known symbol properties and explicit harness assertions.
The constructor path cannot access the pristine Array constructor. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000

namespace JsProof.Test262.ConcatScripts
open Objects

abbrev Shared := SearchEffects.Input
abbrev Term := SearchEffects.Term
abbrev Member := SearchEffects.HookName × Option SearchEffects.Program
abbrev Hooks := List Member

inductive Item where
  | term (value : Term)
  | object (methods : Hooks)
  | getter (body : SearchEffects.Program)
  deriving Lean.ToExpr

inductive Input where
  | shared (value : Shared)
  | methods (hooks : Hooks)
  | throwing (fault : SearchEffects.Fault)
  | record (attrs : List (Key × Item))
  deriving Lean.ToExpr
abbrev Property := SearchScripts.Property
abbrev Fault := SearchEffects.Fault
abbrev lexAll := ArrayLines.lexAll

def localName (s : String) : Bool :=
  RangeScripts.localName s ||
  ["z","Ctor","arr1","arr2","bool","num","str1","item","expected","target","arg",
   "spreadablePoisonedGetter","spreadablePoisonedLengthGetter","spreadableWithBrokenLength",
   "spreadableHasPoisonedIndex","objWithPoisonedLengthToString","objWithPoisonedLengthValueOf",
   "ctor","answer"].contains s

structure Call where
  holder : Input
  explicit : Option Input
  args : List Input
  deriving Lean.ToExpr

inductive Place where
  | base (term : Term)
  | ctor (name : String)
  deriving Lean.ToExpr

inductive Expr where
  | input (v : Input)
  | invoke (call : Call)
  | instanceOf (call : Call) (index : Nat) (kind : CallbackScripts.Instance)
  | tag (id : String)
  | own (id : String) (k : Key)
  | proto (id : String)
  | brand (id : String)
  deriving Lean.ToExpr

inductive Statement where
  | empty (id : String)
  | bind (fresh : Bool) (id : String) (expr : Expr)
  | borrow (base : Term)
  | installTag (id : String)
  | write (base : Place) (k : Property) (v : Input)
  | remove (base : Place) (k : Property)
  | accessor (base : Place) (k : Key) (body : SearchEffects.Program) (config : Option Bool)
  | skip (c : Call)
  | same (neg : Bool) (a b : Expr)
  | strict (a b : Expr)
  | matches (a b : Expr)
  | throws (expected : Fault) (call : Call)
  deriving Lean.ToExpr

namespace Parser
abbrev Reader := SearchScripts.Parser.Reader
abbrev Tokens := SearchScripts.Parser.Tokens

def term : Reader Term
  | .word "void" :: .decimal 0 :: xs => some (.scalar (.constant .undef),xs)
  | .word id :: xs => if localName id then some (.name id,xs)
    else SearchEffects.Parser.term (.word id :: xs)
  | xs => SearchEffects.Parser.term xs

private def slots : Nat → Reader (List (Option Term))
  | _,.rb :: xs => some ([],xs)
  | n+1,.comma :: xs => do
    let (tail,after) ← slots n xs
    return (none :: tail,after)
  | n+1,xs => do
    let (v,rest) ← term xs
    match rest with
    | .rb :: tail => return ([some v],tail)
    | .comma :: tail => do
      let (vs,ending) ← slots n tail
      return (some v :: vs,ending)
    | _ => none
  | _,_ => none

private def shared : Reader Shared
  | .word "new" :: .word "Number" :: .lp :: .word "true" :: .rp :: xs =>
    some (.basic (.basic (.box (.constant (.whole false 1)))),xs)
  | .word "new" :: .word "Number" :: .lp :: .word "false" :: .rp :: xs =>
    some (.basic (.basic (.box (.constant (.whole false 0)))),xs)
  | .word "void" :: .decimal 0 :: xs => some (.basic (.basic (.scalar (.constant .undef))),xs)
  | .lb :: xs => do
    let (items,tail) ← slots xs.length xs
    guard (items.length ≤ Arrays.maxLength)
    return (.basic (.array items),tail)
  | .word id :: xs => do
    if localName id then
      if let some (k,tail) := CallbackScripts.Parser.property xs then
        return (.basic (.read (.name id) k),tail)
      return (.basic (.basic (.name id)),xs)
    RangeScripts.Parser.input (.word id :: xs)
  | xs => RangeScripts.Parser.input xs

private def hook : Reader Member
  | .word id :: .colon :: .word "null" :: xs => do
    return ((← SearchEffects.Parser.hookName id,none),xs)
  | .word id :: .colon :: xs => do
    let (body,tail) ← SearchEffects.Parser.function xs
    return ((← SearchEffects.Parser.hookName id,some body),tail)
  | _ => none

private def methods : Reader Hooks
  | .lc :: xs => do
    let (a,.comma :: tail) ← hook xs | none
    let (b,.rc :: after) ← hook tail | none
    guard (a.1 ≠ b.1)
    return ([a,b],after)
  | _ => none

private def item (xs : Tokens) : Option (Item × Tokens) := do
  if let some (pairs,tail) := methods xs then return (.object pairs,tail)
  let (v,tail) ← term xs
  return (.term v,tail)

private def fields : Nat → Reader (List (Key × Item))
  | _,.rc :: rest => some ([],rest)
  | n+1,xs => do
    let (k,v,tail) ← match xs with
      | .word "get" :: ks => do
        let (k,.lp :: .rp :: .lc :: body) ← SearchScripts.Parser.key ks | none
        let (program,tail) ← SearchEffects.Parser.program body
        pure (k,Item.getter program,tail)
      | _ => do
        let (k,.colon :: rest) ← SearchScripts.Parser.key xs | none
        let (v,tail) ← item rest
        pure (k,v,tail)
    match tail with
    | .rc :: ending => return ([(k,v)],ending)
    | .comma :: more => do
      let (entries,after) ← fields n more
      return ((k,v) :: entries,after)
    | _ => none
  | _,_ => none

def input (xs : Tokens) : Option (Input × Tokens) := do
  if let some (v,tail) := shared xs then return (.shared v,tail)
  if let some (⟨[],.fail e⟩,tail) := SearchEffects.Parser.function xs then
    return (.throwing e,tail)
  if let some (hooks,tail) := methods xs then return (.methods hooks,tail)
  let .lc :: rest := xs | none
  let (entries,after) ← fields rest.length rest
  return (.record entries,after)

def suffixCall (holder : Input) : Reader Call
  | .lp :: xs => do
    let (args,after) ← SearchScripts.Parser.args input xs.length xs
    return (⟨holder,none,args⟩,after)
  | .dot :: .word "call" :: .lp :: xs => do
    let (receiver :: args,after) ← SearchScripts.Parser.args input xs.length xs | none
    return (⟨holder,some receiver,args⟩,after)
  | _ => none

private def instanceKind : String → Option CallbackScripts.Instance
  | "Array" => some .array
  | "Object" => some .object
  | "Boolean" => some .boolean
  | "String" => some .string
  | "Number" => some .number
  | _ => none

def expr : Reader Expr
  | .word id :: .dot :: .word "hasOwnProperty" :: .lp :: xs => do
    guard (localName id)
    if let .word _ :: _ := xs then return ← none
    let (k,.rp :: tail) ← SearchScripts.Parser.key xs | none
    return (.own id k,tail)
  | .word id :: .dot :: .word "getClass" :: .lp :: .rp :: xs => do
    guard (localName id)
    return (.tag id,xs)
  | .word "Object" :: .dot :: .word "getPrototypeOf" :: .lp :: .word id :: .rp :: xs => do
    guard (localName id)
    return (.proto id,xs)
  | .word "Array" :: .dot :: .word "isArray" :: .lp :: .word id :: .rp :: xs => do
    guard (localName id)
    return (.brand id,xs)
  | .word "void" :: .decimal 0 :: xs =>
    some (.input (.shared (.basic (.basic (.scalar (.constant .undef))))),xs)
  | xs => do
    let (v,tail) ← input xs
    if let .dot :: .word "concat" :: rest := tail then
      let (c,ending) ← suffixCall v rest
      if let .lb :: .decimal k :: .rb :: .word "instanceof" :: .word ctor :: after := ending then
        guard (k ≤ ArraySearch.limit)
        return (.instanceOf c k (← instanceKind ctor),after)
      return (.invoke c,ending)
    return (.input v,tail)

private def symbol : Reader Key
  | .word "Symbol" :: .dot :: .word "isConcatSpreadable" :: xs => some (spreadKey,xs)
  | .word "Symbol" :: .dot :: .word "species" :: xs => some (speciesKey,xs)
  | _ => none

def descriptorKey (xs : Tokens) : Option (Key × Tokens) := do
  if let some found := symbol xs then return found
  if let .text text :: rest := xs then
    if text == Assignments.ascii "constructor" then return (ctorKey,rest)
  if let .word _ :: _ := xs then return ← none
  SearchScripts.Parser.key xs

def place : Reader Place
  | .word id :: .dot :: .word "constructor" :: .comma :: xs => do
    guard (localName id)
    return (.ctor id,.comma :: xs)
  | .word id :: .dot :: .word "constructor" :: .lb :: xs => do
    guard (localName id)
    return (.ctor id,.lb :: xs)
  | xs => do
    let (base,rest) ← term xs
    guard (SearchEffects.Parser.storage base)
    return (.base base,rest)

def property : Reader Property
  | .dot :: .word "constructor" :: tail => some (.key ctorKey,tail)
  | .lb :: rest => do
    if let some (k,.rb :: tail) := symbol rest then return (.key k,tail)
    CallbackScripts.Parser.property (.lb :: rest)
  | xs => CallbackScripts.Parser.property xs

end Parser
end JsProof.Test262.ConcatScripts
