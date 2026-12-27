import Test262WrapperRun
import Test262WrapperScan

/-! Closed lexical groups for the two mutable provider variables.
The captured method, the incremented counters, the getter and its
returned binding are determined from source identifiers. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000

namespace JsProof.Test262.Wrappers.Parser
open TypedArrayBrands (Reader Tokens)
open Values (Text)

structure Scope where
  all : List String := []
  counters : List (String × Counter) := []
  functions : List (String × Field) := []

def Scope.fresh (env : Scope) (x : String) :=
  Realm.scriptIdentifier x && !env.all.contains x

def Scope.reserve (env : Scope) (x : String) : Option Scope := do
  guard (env.fresh x)
  return {env with all := x :: env.all}

def Scope.counter (env : Scope) (x : String) :=
  (env.counters.find? (fun item => item.1 == x)).map Prod.snd

def Scope.function (env : Scope) (x : String) :=
  (env.functions.find? (fun item => item.1 == x)).map Prod.snd

def fieldName : String → Option Field
  | "toString" => some .toString
  | "valueOf" => some .valueOf
  | _ => none

def prototype : Reader Family
  | .word "BigInt" :: .dot :: .word "prototype" :: xs => some (.bigint,xs)
  | .word "Symbol" :: .dot :: .word "prototype" :: xs => some (.symbol,xs)
  | _ => none

def capture (env : Scope) : Reader (Scope × Field × String)
  | .word "const" :: .word original :: .gt :: .word "BigInt" :: .dot :: .word "prototype" ::
      .dot :: .word method :: .semi :: tail => do
    return ((← env.reserve original,← fieldName method,original),tail)
  | _ => none

def counter (env : Scope) : Reader (Scope × String)
  | .word "let" :: .word name :: .gt :: .decimal 0 :: .semi :: xs => do
    return ((← env.reserve name,name),xs)
  | _ => none

def ending (tag : String) : Option Text := do
  let '}' :: tail := bytes tag | none
  let '`' :: backwards := tail.reverse | none
  return backwards.reverse.map Char.toNat

def delegated (f : Field) (alias : String) : Reader Body
  | .word start :: .word target :: .dot :: .word "call" :: .lp :: .word "this" ::
    .rp :: .word last :: .semi :: .rc :: .semi :: tail => do
    guard (start = WrapperScan.opener ∧ target = alias ∧ f = .toString)
    return (.append (← ending last),tail)
  | .word target :: .dot :: .word "call" :: .lp :: .word "this" :: .rp :: .word "*" :: rest => do
    guard (target = alias ∧ f = .valueOf)
    let (z,.semi :: .rc :: .semi :: tail) ← BigIntConversion.Parser.big rest | none
    return (.scale z,tail)
  | _ => none

def supplied (env : Scope) (calls : String) (original : Option (Field × String)) :
    Reader (Scope × String × Body)
  | .word "let" :: .word variableName :: .gt :: xs => do
    let next ← env.reserve variableName
    let rest ← match original,xs with
      | some _,.word "function" :: .lp :: .rp :: .lc :: rest => some rest
      | none,.lp :: .rp :: .word "=>" :: .lc :: rest => some rest
      | _,_ => none
    let .question :: .word counterName :: .semi :: .word "return" :: body := rest | none
    guard (counterName = calls)
    match original with
    | some (field,alias) =>
      let (callback,tail) ← delegated field alias body
      return ((next,variableName,callback),tail)
    | none =>
      let (v,.semi :: .rc :: .semi :: tail) ← BigIntConversion.Parser.literal body | none
      return ((next,variableName,.value v),tail)
  | _ => none

def accessor (family : Family) (gets fn : String) : Reader Field
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: xs => do
    let (owner,.comma :: .text key :: .comma :: .lc :: .word "get" :: .colon :: .lp ::
      .rp :: .word "=>" :: .lc :: .question :: .word metric :: .semi :: .word "return" ::
      .word binding :: .semi :: .rc :: rest) ← prototype xs | none
    guard (owner = family ∧ metric = gets ∧ binding = fn)
    let field ← if key = Assignments.ascii "valueOf" then some Field.valueOf
      else if key = Assignments.ascii "toString" then some Field.toString else none
    let tail := match rest with | .comma :: tail => tail | _ => rest
    let .rc :: .rp :: .semi :: tail := tail | none
    return (field,tail)
  | _ => none

def install (family : Family) (env : Scope) (xs : Tokens) :
    Option ((Scope × Edit) × Tokens) := do
  let (env,original,rest) ← match family with
    | .bigint => do
      let ((env,f,name),rest) ← capture env xs
      some (env,some (f,name),rest)
    | .symbol => some (env,none,xs)
  let ((env,gets),rest) ← counter env rest
  let ((env,calls),rest) ← counter env rest
  let ((env,fn,body),rest) ← supplied env calls original rest
  let (field,tail) ← accessor family gets fn rest
  guard (!env.functions.any (fun entry => decide (entry.2 = field)))
  if let some (captured,_) := original then guard (captured = field)
  let next : Scope :=
    {env with
      counters := (gets,.gets field) :: (calls,.calls field) :: env.counters
      functions := (fn,field) :: env.functions}
  return ((next,.install field body),tail)

def body : Reader Body
  | .word "null" :: .semi :: xs => some (.null,xs)
  | .word "undefined" :: .semi :: xs => some (.undef,xs)
  | .word "function" :: .lp :: .rp :: .lc :: xs => do
    let .semi :: tail ← BigIntConversion.Parser.failBody xs | none
    return (.fail,tail)
  | _ => none

def change (family : Family) (env : Scope) : Reader Edit
  | .word name :: .gt :: xs => do
    let f ← env.function name
    let (v,tail) ← body xs
    return (.reassign f v,tail)
  | .word "assert" :: .lp :: .word "delete" :: .word "Symbol" :: .dot :: .word "prototype" ::
    .lb :: .word "Symbol" :: .dot :: .word "toPrimitive" :: .rb :: .rp :: .semi :: tail => do
    guard (family = .symbol)
    return (.deleteExotic,tail)
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word "Symbol" ::
    .dot :: .word "prototype" :: .comma :: .word "Symbol" :: .dot :: .word "toPrimitive" ::
    .comma :: .lc :: .word "value" :: .colon :: .word v :: .rc :: .rp :: .semi :: tail => do
    guard (family = .symbol ∧ (v = "null" ∨ v = "undefined"))
    return (.overrideExotic (v == "null"),tail)
  | _ => none

end JsProof.Test262.Wrappers.Parser
