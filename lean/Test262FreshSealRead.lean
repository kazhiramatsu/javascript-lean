import Test262FreshSealAllocation
import Test262RuntimeLex
import Test262Source

/-! The operand is constructed in the fresh Script realm. Bindings,
computed constructor names, subclassing, user callbacks and arbitrary
arguments are excluded. Only an explicitly empty callback is admitted.
All tokens including the final semicolon must be consumed. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.FreshSeal
open JsProof.Test262.Runtime (Tokens Lexeme)
open Objects.TypedArrays (Element)

def lexAll (s : String) : Result Tokens := do
  let chars := bytes s
  let some ts := Runtime.Lex.scan false (chars.length + 1) true chars
    | reject "syntax" "unsupported constructor token"
  return ts

theorem scanned {s : String} {ts : Tokens} (ok : lexAll s = .ok ts) :
    Runtime.Lex.Scanned false true (bytes s) ts := by
  dsimp only [lexAll] at ok
  cases hit : Runtime.Lex.scan false ((bytes s).length + 1) true (bytes s) with
  | none => rw [hit] at ok;cases ok
  | some other => rw [hit] at ok;cases ok;exact Runtime.Lex.scan_sound hit

def sameLine (afterAsync : Bool) : Tokens → Bool
  | [] => true
  | t :: ts =>
    let arrow := match t.lexeme with
      | .arrow => true
      | _ => false
    let asyncNext := match t.lexeme with
      | .word "async" => true
      | _ => false
    (!(t.line && (afterAsync || arrow))) && sameLine asyncNext ts

def elementNames : List Element :=
  [.int8,.uint8,.clamped,.int16,.uint16,.int32,.uint32,.float16,.float32,.float64,
    .bigInt64,.bigUint64]

def typedName (x : String) : Option Element :=
  elementNames.find? (fun e => decide (e.name = x))

theorem typed_roundtrip (e : Element) : typedName e.name = some e := by cases e <;> rfl

def noArgs : String → Option Invocation
  | "Map" => some (.noArgs .map)
  | "Set" => some (.noArgs .set)
  | "WeakMap" => some (.noArgs .weakMap)
  | "WeakSet" => some (.noArgs .weakSet)
  | "Error" => some (.noArgs .error)
  | "EvalError" => some (.noArgs .evalError)
  | "RangeError" => some (.noArgs .rangeError)
  | "ReferenceError" => some (.noArgs .referenceError)
  | "SyntaxError" => some (.noArgs .syntaxError)
  | "TypeError" => some (.noArgs .typeError)
  | "URIError" => some (.noArgs .uriError)
  | "ArrayBuffer" => some (.buffer false 0)
  | "SharedArrayBuffer" => some (.buffer true 0)
  | "RegExp" => some .regexpEmpty
  | "Function" => some (.compiled .function)
  | other => (typedName other).map Invocation.typed

def reflected : List Lexeme → Option Invocation
  | [.lp,.rp,.arrow,.lc,.rc,.rp,.dot,.word "constructor",.rp,.lp,.rp,.rp,.semi] =>
    some (.compiled .arrow)
  | [.word "async",.lp,.rp,.arrow,.lc,.rc,.rp,.dot,.word "constructor",.rp,.lp,.rp,.rp,.semi] =>
    some (.compiled .asyncArrow)
  | [.word "async",.word "function",.lp,.rp,.lc,.rc,.rp,.dot,.word "constructor",.rp,.lp,.rp,
      .rp,.semi] => some (.compiled .asyncFunction)
  | [.word "function",.star,.lp,.rp,.lc,.rc,.rp,.dot,.word "constructor",.rp,.lp,.rp,.rp,.semi] =>
    some (.compiled .generator)
  | [.word "async",.word "function",.star,.lp,.rp,.lc,.rc,.rp,.dot,.word "constructor",.rp,
      .lp,.rp,.rp,.semi] => some (.compiled .asyncGenerator)
  | _ => none

def operand : List Lexeme → Option Invocation
  | .lp :: .word "Object" :: .dot :: .word "getPrototypeOf" :: .lp :: ts => reflected ts
  | [.word name,.lp,.rp,.rp,.semi] => noArgs name
  | [.word "AggregateError",.lp,.lb,.rb,.rp,.rp,.semi] => some .aggregateEmpty
  | [.word "RegExp",.lp,.str [],.rp,.rp,.semi] => some .regexpEmpty
  | [.word "ArrayBuffer",.lp,.number n,.rp,.rp,.semi] => some (.buffer false n)
  | [.word "SharedArrayBuffer",.lp,.number n,.rp,.rp,.semi] => some (.buffer true n)
  | [.word "DataView",.lp,.word "new",.word "ArrayBuffer",.lp,.number n,.rp,.rp,.rp,.semi] =>
    some (.dataView n)
  | [.word "Proxy",.lp,.lc,.rc,.comma,.lc,.rc,.rp,.rp,.semi] => some .emptyProxy
  | [.word "WeakRef",.lp,.lc,.rc,.rp,.rp,.semi] => some .weakRefObject
  | [.word "FinalizationRegistry",.lp,.lp,.rp,.arrow,.lc,.rc,.rp,.rp,.semi] =>
    some .registryEmptyCleanup
  | [.word "Promise",.lp,.lp,.rp,.arrow,.lc,.rc,.rp,.rp,.semi] => some .promiseEmptyExecutor
  | _ => none

def parse (ts : Tokens) : Option Invocation := do
  guard (sameLine false ts)
  let .word "Object" :: .dot :: .word "seal" :: .lp :: .word "new" :: rest :=
    ts.map Runtime.Token.lexeme | none
  operand rest

theorem restricted {ts : Tokens} {c : Invocation} (ok : parse ts = some c) :
    sameLine false ts = true := by
  unfold parse at ok
  cases guardEq : sameLine false ts with
  | true => rfl
  | false => rw [guardEq] at ok;cases ok

end JsProof.Test262.FreshSeal
