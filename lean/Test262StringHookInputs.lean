import Test262StringHookRun
import Test262StringEditionInputs

/-! A parameterless ordinary method captures its dynamic this and its
own arguments object. The counter, result, pattern and the two mutable
captures all have distinct, non-global binding names. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.StringHook.Parser
open TypedArrayBrands (Reader Tokens)
open Values (Text Datum)
open Objects.Strings.Protocol (Method)

structure Names where
  pattern : String
  result : String
  count : String
  thisVal : String
  args : String

def Names.all (n : Names) := [n.pattern,n.result,n.count,n.thisVal,n.args]

def fresh : List String → Bool
  | [] => true
  | x :: xs => Realm.scriptIdentifier x && !xs.contains x && fresh xs

def empty : Reader String
  | .word "var" :: .word name :: .gt :: .lc :: .rc :: .semi :: xs => do
    guard (Realm.scriptIdentifier name)
    return (name,xs)
  | _ => none

def names (pattern : String) : Reader Names := fun ts => do
  let (ret,.word "var" :: .word count :: .gt :: .decimal 0 :: .semi ::
    .word "var" :: .word recv :: .comma :: .word args :: .semi :: xs) ← empty ts | none
  let ids := Names.mk pattern ret count recv args
  guard (fresh ids.all)
  return (ids,xs)

def tick (name : String) : Tokens → Option Tokens
  | .word id :: .word "+=" :: .decimal 1 :: .semi :: rest
  | .word id :: .question :: .semi :: rest =>
    if id = name then some rest else none
  | _ => none

def assignment (name : String) : Reader Symbols.Constant
  | .word obj :: .lb :: .word "Symbol" :: .dot :: .word prop :: .rb :: .gt ::
      .word "function" :: .lp :: .rp :: .lc :: xs => do
    guard (obj = name)
    return (← Symbols.lookup prop,xs)
  | _ => none

def capture (n : Names) : Reader Symbols.Constant := fun ts => do
  let (hook,ts) ← assignment n.pattern ts
  let .word that :: .gt :: .word "this" :: .semi :: .word args :: .gt :: .word "arguments" ::
    .semi :: .word "return" :: .word result :: .semi :: .rc :: .semi :: tail ← tick n.count ts
    | none
  guard (that = n.thisVal ∧ args = n.args ∧ result = n.result)
  return (hook,tail)

def thrower : Tokens → Option Tokens
  | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .rp :: .semi ::
      .rc :: xs => some xs
  | _ => none

def poison (name : String) : Reader (Symbols.Constant × Body)
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word obj :: .comma ::
      .word "Symbol" :: .dot :: .word prop :: .comma :: .lc :: .word "get" :: rest => do
    guard (obj = name)
    let .lp :: .rp :: .lc :: ys := (match rest with
      | .colon :: .word "function" :: ys => ys
      | ys => ys) | none
    let .rc :: .rp :: .semi :: xs ← thrower ys | none
    return ((← Symbols.lookup prop,.getter),xs)
  | xs => do
    let (hook,body) ← assignment name xs
    let .semi :: rest ← thrower body | none
    return ((hook,.throwing),rest)

def method : String → Option Method
  | "match" => some .matching
  | "matchAll" => some .matchAll
  | "replace" => some .replace
  | "replaceAll" => some .replaceAll
  | "search" => some .search
  | "split" => some .split
  | _ => none

abbrev Alias := Option (String × Text)

def alias (n : Names) : Reader Alias
  | .word "var" :: .word name :: .gt :: .text s :: .semi :: rest => do
    guard (StringEdition.Parser.available name n.all)
    return (some (name,s),rest)
  | xs => some (none,xs)

def source (known : Alias) : Reader Text
  | .text s :: xs => some (s,xs)
  | .word name :: xs => do
    let (id,s) ← known
    guard (name = id)
    return (s,xs)
  | _ => none

def datum (known : Alias) : Reader Datum
  | .word "undefined" :: xs => some (.undef,xs)
  | xs => do
    let (s,rest) ← source known xs
    return (.text s,rest)

def invocation (known : Alias) (name : String) (hook : Symbols.Constant) :
    Reader (Method × Text × Datum) := fun ts => do
  let (s,.dot :: .word f :: .lp :: .word arg :: xs) ← source known ts | none
  let m ← method f
  guard (arg = name ∧ StringEdition.identifierOf m.hook = hook)
  match xs with
  | .rp :: rest => return ((m,s,.undef),rest)
  | .comma :: rest =>
    let (d,.rp :: tail) ← datum known rest | none
    return ((m,s,d),tail)
  | _ => none

end JsProof.Test262.StringHook.Parser
