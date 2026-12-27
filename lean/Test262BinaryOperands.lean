import Test262BinaryMethods

/-!
Require the entire digit string to belong to the selected radix. Decode
only a closed, single-expression Script when an eval operand occurs.
Decoded strings use ASCII, non-breaking space and the two Unicode line
separators. A lone surrogate never becomes an identifier or whitespace.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BinaryScript
open Values Objects
open GeneratorMeta (V key str flag num unpack repack guarded)
open Objects.Compound (Binary)

open JsProof.Test262.Runtime (Lexeme Token)

namespace Read

inductive BigLiteral (raw : Text) : Int → Prop where
  | digits : Numeral.shape raw = some a → a.legacy = false →
      Numeral.Spelling a.base false a.digits ds →
      NumericText.Scans a.base 0 0 ds n → n.rest.isEmpty = true →
      ds.isEmpty = false → BigLiteral raw (n.value : Int)

theorem big_iff : big raw = some i ↔ BigLiteral raw i := by
  constructor
  · intro ok
    unfold big at ok
    cases sh : Numeral.shape raw with
    | none => rw [sh] at ok; cases ok
    | some a =>
      rw [sh] at ok
      dsimp only at ok
      cases old : a.legacy with
      | true => rw [old] at ok; cases ok
      | false =>
        rw [old] at ok
        cases spelling : Numeral.strip a.base false a.digits with
        | none => rw [spelling] at ok; cases ok
        | some ds =>
          rw [spelling] at ok
          let n := NumericText.scan a.base 0 0 ds
          change magnitude n ds = some i at ok
          unfold magnitude at ok
          cases rest : n.rest.isEmpty <;> rw [rest] at ok
          · cases ok
          cases empty : ds.isEmpty <;> rw [empty] at ok
          · cases ok
            exact .digits sh old (Numeral.spelling spelling) (NumericText.scan_complete ..) rest empty
          · cases ok
  · intro lit
    cases lit with
    | @digits a ds n sh old spelled scanned rest nonempty =>
      unfold big
      rw [sh]
      dsimp only
      rw [old]
      change (match Numeral.strip a.base false a.digits with
         | none => none
         | some t => magnitude (NumericText.scan a.base 0 0 t) t) = _
      rw [spelled.result]
      change magnitude (NumericText.scan a.base 0 0 ds) ds = _
      rw [scanned.result,magnitude,rest,nonempty]
      rfl

def evalBytes : Text → Option Runtime.Input
  | [] => some []
  | c :: cs => do
    let rest ← evalBytes cs
    if c < 128 then return Char.ofNat c :: rest
    if c = 0xa0 then return Char.ofNat 194 :: Char.ofNat 160 :: rest
    if c = 0x2028 || c = 0x2029 then
      return Char.ofNat 226 :: Char.ofNat 128 :: Char.ofNat (c - 0x2028 + 168) :: rest
    none

def evalTokens (s : Text) : Option Tokens := do
  let cs ← evalBytes s
  Lex.scan (cs.length+1) false cs

theorem eval_bytes (ok : evalTokens s = some ts) :
    ∃ cs, evalBytes s = some cs ∧ Lex.Scanned false cs ts := by
  unfold evalTokens at ok
  cases h : evalBytes s with
  | none => rw [h] at ok; cases ok
  | some cs => rw [h] at ok; exact ⟨cs,rfl,Lex.sound ok⟩

def call (recur : Nat → Reader Expr) (ctor : Bool) (name : Builtin) : Reader Expr
  | ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: rest => some (.invoke ctor name none,rest)
  | ⟨.lp,_⟩ :: t => do
    let (arg,t) ← recur 2 t
    let ⟨.rp,_⟩ :: rest := t | none
    return (.invoke ctor name (some arg),rest)
  | rest => if ctor then some (.invoke true name none,rest) else none

def primary (strict : Bool) (recur : Nat → Reader Expr) : Reader Expr
  | ⟨.lp,_⟩ :: t => do
    if let ⟨.word kw,_⟩ :: _ := t then
      if FunctionText.recognizes kw then
        if let some out := immediate strict t then return out
    let (expr,t) ← recur 1 t
    let ⟨.rp,_⟩ :: rest := t | none
    return (.group expr,rest)
  | ⟨.word "eval",_⟩ :: ⟨.lp,_⟩ :: ⟨.str body,_⟩ :: ⟨.rp,_⟩ :: rest => do
    let inner ← evalTokens body
    guard (statementStart inner)
    let (expr,t) ← recur 1 inner
    guard (t.isEmpty || t matches [⟨.semi,_⟩])
    return (.direct expr,rest)
  | ⟨.lc,_⟩ :: t => do
    let (fs,t) ← fields strict (t.length+1) t
    return (.object fs,t)
  | ⟨.word "new",_⟩ :: ⟨.word name,_⟩ :: t => do
    let which ← builtin name
    call recur true which t
  | ⟨.word "Number",_⟩ :: ⟨.dot,_⟩ :: ⟨.word name,_⟩ :: t => do
    if name = "isNaN" then return ← call recur false .numberIsNaN t
    return (.literal (.primitive (.number (← constant name))),t)
  | ⟨.str value,_⟩ :: t => some (.literal (.primitive (.text value)),t)
  | ⟨x,_⟩ :: t => do
    if let some op := unary x then
      let (arg,t) ← recur 14 t
      return (.unary op arg,t)
    let .word name := x | none
    if FunctionText.recognizes name then
      let (c,rest) ← method strict (⟨.word name,false⟩::t)
      return (.closure c,rest)
    if let some which := builtin name then return ← call recur false which t
    let v ← word strict name
    if let .name x := v then
      if let some out := referenceTail x t then return out
    return (v,t)
  | [] => none

def atom (strict : Bool) (recur : Nat → Reader Expr) (ts : Tokens) : Option (Expr × Tokens) := do
  let (x,t) ← primary strict recur ts
  match t with
  | ⟨.dot,_⟩ :: ⟨.word "toString",_⟩ :: ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: rest =>
    return (.stringify x,rest)
  | _ => return (x,t)

end Read

end JsProof.Test262.BinaryScript
