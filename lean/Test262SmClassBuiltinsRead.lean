import Test262SmClassBuiltinsHelpers

/-!
Read constructor names, actual argument sites, the typed-array loop and the conditional shared buffer. Distinguish foreign and local DataView input constructors. A syntactic group bound only limits source recognition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassBuiltins
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken numberToken)
open GeneratorMeta (ascii)
open TypedArrays (Element)

def roster : List Element → Tokens → Option Tokens
  | [],_ => none
  | [e],t => take [.word e.name,.rb] t
  | e::es,t => do roster es (← take [.word e.name,.comma] t)

def typed (t : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "testBuiltinTypedArrays",.lp,.rp,.lc,
    .word "let",.word "typedArrays",.eq,.lb] t
  let t ← roster Columns t
  let t ← take [.semi,.word "for",.lp,.word "let",.word "array",.word "of",.word "typedArrays",
    .rp,.lc] t
  let invoke : List Lexeme := [.word "testBuiltin",.lp,.word "array"]
  let t ← take [.rp,.semi] (← take invoke t)
  let t ← take [.comma,.number 5,.rp,.semi] (← take invoke t)
  let t ← take [.comma,.word "new",.word "array",.lp,.rp,.rp,.semi] (← take invoke t)
  take [.comma,.word "new",.word "ArrayBuffer",.lp,.rp,.rp,.semi,.rc,.rc] (← take invoke t)

def empty : String → Option Job
  | "Function" => some .function
  | "Object" => some .object
  | "Boolean" => some .boolean
  | "Error" => some .error
  | "EvalError" => some (.native .evalError)
  | "RangeError" => some (.native .rangeError)
  | "ReferenceError" => some (.native .reference)
  | "SyntaxError" => some (.native .syntaxError)
  | "TypeError" => some (.native .typeError)
  | "URIError" => some (.native .uri)
  | "Number" => some .number
  | "Date" => some (.date .current)
  | "RegExp" => some (.regexp .empty)
  | "Map" => some (.collection .map)
  | "Set" => some (.collection .set)
  | "WeakMap" => some (.collection .weakMap)
  | "WeakSet" => some (.collection .weakSet)
  | "ArrayBuffer" => some .buffer
  | "String" => some .string
  | "Array" => some (.array .empty)
  | _ => none

def terminated (j : Job) (parts : List Lexeme) (t : Tokens) : Option (Job × Tokens) := do
  pure (j,← take [.rp,.semi] (← take parts t))

def supplied (name : String) (t : Tokens) : Option (Job × Tokens) :=
  match name with
  | "Date" => terminated (.date .instant) [.number 5] t <|>
    terminated (.date .components) [.number 5,.comma,.number 10] t
  | "RegExp" => terminated (.regexp .literal) [regex] t <|>
    terminated (.regexp .string) [.str (ascii "String Argument")] t
  | "DataView" => terminated (.data false) [.word "new",.word "ArrayBuffer",.lp,.rp] t <|>
    terminated (.data true) [.word "new",.lp,.word "$262",.dot,.word "createRealm",.lp,.rp,
      .dot,.word "global",.dot,.word "ArrayBuffer",.rp,.lp,.rp] t
  | "Array" => terminated (.array .count) [.number 15] t <|>
    terminated (.array .whole) [.tenths 3 0] t <|>
    terminated (.array .singleton) [.str (ascii "non-length one-arg")] t <|>
    terminated (.array .mixed) [.number 5,.comma,.number 10,.comma,.number 15,.comma,
      .str (ascii "these are elements")] t
  | "Promise" => do
    terminated .promise [.arrow,.lc,.rc] (← tight (← take [.word "_"] t))
  | _ => none

def one (t : Tokens) : Option (Job × Tokens) := do
  let ⟨.word name,_⟩::t ← take [.word "testBuiltin",.lp] t | none
  match t with
  | ⟨.comma,_⟩::more => supplied name more
  | _ => terminated (← empty name) [] t

def group : Nat → Tokens → Option (List Job × Tokens)
  | 0,_ => none
  | fuel+1,t => do
    match t with
    | ⟨.word "testBuiltin",_⟩::_ =>
      let (row,t) ← one t
      let (rows,t) ← group fuel t
      pure (row::rows,t)
    | _ => pure ([],t)

def parse (t : Tokens) : Option Program := do
  let (assertions,properties,t) ← helpers t
  let t ← typed t
  let (before,t) ← group 128 t
  let t ← take [.word "testBuiltinTypedArrays",.lp,.rp,.semi] t
  let (after,t) ← group 128 t
  let [] ← take [.word "if",.lp,.word "this",.dot,.word "SharedArrayBuffer",.rp,
    .word "testBuiltin",.lp,.word "SharedArrayBuffer",.rp,.semi] t | none
  pure ⟨assertions,properties,before,after⟩

end JsProof.Test262.SmClassBuiltins
