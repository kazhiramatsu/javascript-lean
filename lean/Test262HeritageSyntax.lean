import Test262Class
import Test262Arrow
import Test262RealmNames

/-!
A single family of empty subclasses in one Script realm. Only constructor
choice, argument effects, abrupt completions and prototype reachability
are observable. The concrete intrinsic names remain part of the program.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Heritage
open Values Objects Classes

inductive Typed where
  | int8 | uint8 | clamped | int16 | uint16 | int32 | uint32
  | bigInt64 | bigUint64 | float32 | float64
  deriving Repr, DecidableEq, Lean.ToExpr

def Typed.bytes : Typed → Nat
  | .int8 | .uint8 | .clamped => 1
  | .int16 | .uint16 => 2
  | .int32 | .uint32 | .float32 => 4
  | .bigInt64 | .bigUint64 | .float64 => 8

inductive ErrorKind where
  | plain | range | syntaxError | typeError | reference | uri | eval
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Builtin where
  | object | array | buffer (shared : Bool) | view | typed (kind : Typed)
  | bool | number | string | function | date | regexp | promise | weakRef
  | error (kind : ErrorKind) | aggregate
  | map (weak : Bool) | set (weak : Bool)
  | symbol | bigint
  deriving Repr, DecidableEq, Lean.ToExpr

def builtin : String → Option Builtin
  | "Object" => some .object
  | "Array" => some .array
  | "ArrayBuffer" => some (.buffer false)
  | "SharedArrayBuffer" => some (.buffer true)
  | "DataView" => some .view
  | "Int8Array" => some (.typed .int8)
  | "Int16Array" => some (.typed .int16)
  | "Int32Array" => some (.typed .int32)
  | "Uint8Array" => some (.typed .uint8)
  | "Uint8ClampedArray" => some (.typed .clamped)
  | "Uint16Array" => some (.typed .uint16)
  | "Uint32Array" => some (.typed .uint32)
  | "BigInt64Array" => some (.typed .bigInt64)
  | "BigUint64Array" => some (.typed .bigUint64)
  | "Float32Array" => some (.typed .float32)
  | "Float64Array" => some (.typed .float64)
  | "Boolean" => some .bool
  | "Number" => some .number
  | "String" => some .string
  | "Function" => some .function
  | "Date" => some .date
  | "RegExp" => some .regexp
  | "Promise" => some .promise
  | "WeakRef" => some .weakRef
  | "AggregateError" => some .aggregate
  | "Error" => some (.error .plain)
  | "EvalError" => some (.error .eval)
  | "RangeError" => some (.error .range)
  | "ReferenceError" => some (.error .reference)
  | "SyntaxError" => some (.error .syntaxError)
  | "TypeError" => some (.error .typeError)
  | "URIError" => some (.error .uri)
  | "Map" => some (.map false)
  | "WeakMap" => some (.map true)
  | "Set" => some (.set false)
  | "WeakSet" => some (.set true)
  | "Symbol" => some .symbol
  | "BigInt" => some .bigint
  | _ => none

def classBinding (s : String) : Bool :=
  match bytes s with
  | [] => false
  | c :: tail => 'A' ≤ c && c ≤ 'Z' && tail.all idPart && (builtin s).isNone &&
    !["NaN","Infinity","Test262Error","Reflect","Math","JSON","Proxy","Atomics",
      "Intl","WebAssembly","FinalizationRegistry","Float16Array"].any (fun x => x == s)

inductive Arg where
  | absent
  | natural (n : Nat)
  | text (s : Text)
  | emptyArray
  | emptyObject
  | freshBuffer (size : Nat)
  | buffer (variableName : String)
  | executor (arrow : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Body where
  | default
  | empty
  | returns (v : Datum)
  | superEmpty
  | forward (param : String)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Declaration where
  name : String
  parent : String
  isExpression : Bool
  body : Body
  deriving Repr, DecidableEq, Lean.ToExpr

def Declaration.classDecl (d : Declaration) : ClassDecl :=
  ⟨d.name,some d.parent,[]⟩

inductive Failure where
  | reference | typeError
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Expect where
  | normal (variableName : Option String)
  | raises (error : Failure)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Construction where
  name : String
  arg : Arg
  expect : Expect
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Statement where
  | declare (d : Declaration)
  | buffer (name : String) (size : Nat)
  | construct (request : Construction)
  | instanceOf (variableName target : String) (positive : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

def Statement.assertion : Statement → Bool
  | .instanceOf .. | .construct ⟨_,_,.raises _⟩ => true
  | _ => false

structure Program where
  parent : String
  builtin : Builtin
  statements : List Statement
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Tokens := Source.Tokens

/-- The only slash admitted outside a string starts a line comment.
    Preserve its byte width and both kinds of ASCII line terminator.
    In particular an arrow or a return cannot cross a comment newline. -/
private def mask : Nat → Bool → List Char → List Char → Option String
  | _, _, [], acc => some (String.ofList acc.reverse)
  | 0, _, _ :: _, _ => none
  | n+1, true, c :: cs, acc =>
    if c = '\r' ∨ c = '\n' then mask n false cs (c :: acc)
    else mask n true cs (' ' :: acc)
  | n+1, false, '/' :: '/' :: cs, acc => mask n true cs (' ' :: ' ' :: acc)
  | _+1, false, '/' :: _, _ => none
  | n+1, false, c :: cs, acc => do
    if c = '\'' ∨ c = '"' then
      let (_,tail) ← Text.quoted c cs
      let raw := cs.take (cs.length - tail.length)
      mask n false tail (raw.reverse ++ c :: acc)
    else mask n false cs (c :: acc)

def prepare (s : String) : Option String := do
  let raw := bytes s
  if raw.any (fun c => c == '/') then
    guard (raw.all (fun c => c.toNat < 128))
    mask raw.length false raw []
  else return s

def lexAll (s : String) : Result Tokens :=
  match prepare s with
  | some text => Arrow.lexAll text
  | none => reject "syntax" "unsupported comment or literal"

theorem lexed_arrow {s : String} {ts : Tokens} (ok : lexAll s = .ok ts) :
    ∃ original transformed, prepare s = some original ∧
      Arrow.prepare original = some transformed ∧ Source.lexAll transformed = .ok ts ∧
      ts.all Arrow.adjacent = true := by
  rw [lexAll] at ok
  cases key : prepare s with
  | none => rw [key] at ok; cases ok
  | some original =>
    rw [key] at ok
    obtain ⟨transformed,rest⟩ := Arrow.checked ok
    exact ⟨original,transformed,rfl,rest⟩

end JsProof.Test262.Heritage
