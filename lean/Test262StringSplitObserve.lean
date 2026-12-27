import Test262StringSplitInput

/-! Observations include the inherited constructor, exact length and
the entire sequence. A loop must start at zero, test a length already
compared to the result length, and advance by exactly one. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12500

namespace JsProof.Test262.StringSplit.Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close)
open Values (Text)

structure Scope where
  names : List String := []
  bound : Option (String × StringCalls.Input) := none
  alias : Option (String × Objects.Strings.Sticky.Pattern) := none
  reference : Option (String × List Text) := none

def Scope.safe (env : Scope) (name : String) :=
  Realm.scriptIdentifier name && !env.names.contains name

def constructor (name : String) (ts : Tokens) : Option Tokens := do
  let tail ← match ts with
    | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "typeof" :: .word obj ::
        .comma :: .text tag :: rest => do
      guard (obj = name ∧ tag = Assignments.ascii "object")
      close none rest
    | rest => some rest
  let .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word obj :: .dot ::
      .word "constructor" :: .comma :: .word "Array" :: rest := tail | none
  guard (obj = name)
  close none rest

def literalFields (name : String) (i : Nat) : Nat → Tokens → Option (List Text)
  | 0,[] => some []
  | k+1,.word "assert" :: .dot :: .word "sameValue" :: .lp :: .word obj :: .lb ::
      .decimal j :: .rb :: .comma :: .text t :: rest => do
    guard (obj = name ∧ j = i)
    return t :: (← literalFields name (i+1) k (← close none rest))
  | _,_ => none

def refFields (result ref : String) (i : Nat) : Nat → Tokens → Option Unit
  | 0,[] => some ()
  | k+1,.word "assert" :: .dot :: .word "sameValue" :: .lp :: .word a :: .lb ::
      .decimal j :: .rb :: .comma :: .word b :: .lb :: .decimal l :: .rb :: rest => do
    guard (j = i ∧ l = i ∧ ((a = result ∧ b = ref) ∨ (a = ref ∧ b = result)))
    refFields result ref (i+1) k (← close none rest)
  | _,_ => none

inductive Element where
  | atIndex (name : String)
  | charAt (name : String)
  deriving DecidableEq

def element (index : String) : Reader Element
  | .word obj :: .lb :: .word i :: .rb :: xs => do
    guard (i = index)
    return (.atIndex obj,xs)
  | .word obj :: .dot :: .word "charAt" :: .lp :: .word i :: .rp :: xs => do
    guard (i = index)
    return (.charAt obj,xs)
  | _ => none

def loop (env : Scope) (name ref : String) (wanted : Element) : Tokens → Option Unit
  | .word "for" :: .lp :: .word "var" :: .word i :: .gt :: .decimal 0 :: .semi ::
      .word j :: .logical .coalesce :: .word len :: .dot :: .word "length" :: .semi ::
      .word k :: .question :: .rp :: .lc :: .word "assert" :: .dot :: .word "sameValue" ::
      .lp :: xs => do
    guard (env.safe i && j == i && k == i && (len == name || len == ref))
    let (a,.comma :: rest) ← element i xs | none
    let (b,tail) ← element i rest
    guard ((a = .atIndex name ∧ b = wanted) ∨ (b = .atIndex name ∧ a = wanted))
    let [.rc] ← close (some i) tail | none
    return ()
  | _ => none

def observe (env : Scope) (name : String) (ts : Tokens) : Option Expected := do
  let .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word obj :: .dot ::
      .word "length" :: .comma :: xs ← constructor name ts | none
  guard (obj = name)
  match xs with
  | .decimal n :: rest =>
    guard (env.reference.isNone ∧ n ≤ Objects.Arrays.maxLength)
    return .literal (← literalFields name 0 n (← close none rest))
  | .word ref :: .dot :: .word "length" :: rest =>
    let tail ← close none rest
    if let some (id,values) := env.reference then
      guard (id = ref)
      match tail with
      | .word "for" :: _ => loop env name ref (.atIndex ref) tail
      | _ =>
        let n := if values.isEmpty && !tail.isEmpty then 1 else values.length
        refFields name ref 0 n tail
      return .literal values
    let (id,_) ← env.bound
    guard (id = ref)
    loop env name ref (.charAt ref) tail
    return .units
  | _ => none

end JsProof.Test262.StringSplit.Parser
