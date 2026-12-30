import Test262StringPaddingLoopInvoke
import Test262StringPaddingLoopScan

/-! Closed per-line syntax, including ordinary calls, proxy trap
construction and loop assignments. Raw line boundaries preserve ASI
and forbid cuts across arrows, return operands or comments. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
namespace JsProof.Test262.StringPaddingLoop
open Objects
open Objects.Strings.Build
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open Values (Datum Text Number)
open TypedArrayBrands (Tokens Reader)

def side : String → Option Side
  | "padStart" => some .start
  | "padEnd" => some .finish
  | _ => none

def data : Lex.Kind → Option Datum
  | .decimal n => do guard (n ≤ 9007199254740991); return .number (Number.ofNat n)
  | .word "undefined" => some .undef
  | .word "null" => some .null
  | .word "NaN" => some (.number .nan)
  | .text t => some (.text t)
  | _ => none

def atom (x : Datum) := Argument.plain (.simple (.atom (.datum x)))

def argument : Reader Argument
  | .lc :: .rc :: tail => some (.plain (.simple (.bare false)),tail)
  | .lc :: .word "toString" :: .colon :: .lp :: .rp :: .word "=>" :: token ::
      .rc :: tail => do
    let result ← data token
    let body : StringScripts.Body := ⟨none,.give (.atom (.datum result))⟩
    return (.plain (.object [(Conversion.toStringKey,.method body)]),tail)
  | .lb :: a :: .comma :: b :: .comma :: c :: .rb :: tail => do
    return (.triple (← data a) (← data b) (← data c),tail)
  | .word "Symbol" :: .lp :: .text t :: .rp :: tail =>
    some (.plain (.simple (.atom (.symbol (some (.text t))))),tail)
  | .sign true :: .decimal n :: tail => some (.decimal ⟨true,n,0⟩,tail)
  | .fraction c e :: tail => some (.decimal ⟨false,c,e⟩,tail)
  | other::tail => do return (atom (← data other),tail)
  | [] => none

def directCall (want : Option Text) : Reader Direct
  | .text s :: .dot :: .word m :: .lp :: ts => do
    let side ← side m
    let (x,rest) ← argument ts
    match rest with
    | .rp :: tail => return (⟨side,s,[x],want⟩,tail)
    | .comma :: more =>
      let (y,.rp :: tail) ← argument more | none
      return (⟨side,s,[x,y],want⟩,tail)
    | _ => none
  | _ => none

def borrowed : Reader (String × Borrow)
  | .word "String" :: .dot :: .word "prototype" :: .dot :: .word m :: .dot ::
    .word "call" :: .lp :: .word obj :: .comma :: .decimal n :: .comma ::
    .text fill :: .rp :: tail => do
    guard (n ≤ 9007199254740991)
    return ((obj,⟨← side m,n,fill⟩),tail)
  | _ => none

inductive Item where
  | trivia
  | badThis (x : String)
  | attempt
  | borrowed (name : String) (call : Borrow)
  | endCall
  | endBlock
  | proxy (x : String)
  | get (x field : String)
  | absent (x y : String)
  | arrow (x : String) (n : Nat)
  | raises (s : Text)
  | use (x : String) (b : Borrow) (want : Text)
  | direct (d : Direct)
  | reject (d : Direct)
  | assign (x : String) (s : Text)
  | loop (index name : String) (count : Nat)
  | append (out src index again : String)
  | preview (side : Side) (acc : String) (s : Text) (base : Nat) (index filler : String)
  | arity (side : Side) (n : Nat)
  deriving Repr, Lean.ToExpr

def padding (style : Side) (acc : String) (body : Text) : Tokens → Option Item
  | [.text s,.dot,.word method,.lp,.decimal n,.sign false,.word ix,.comma,
      .word varName,.rp,.rp,.semi] => do
    guard (body = s ∧ side method = some style)
    return .preview style acc s n ix varName
  | _ => none

def positive : Tokens → Option Item
  | .text s :: .comma :: .word "String" :: rest => do
    let ((x,b),[.rp,.semi]) ← borrowed (.word "String" :: rest) | none
    return .use x b s
  | .text s :: .comma :: rest => do
    let (d,[.rp,.semi]) ← directCall (some s) rest | none
    return .direct d
  | .word acc :: .sign false :: .text s :: .comma :: rest => padding .start acc s rest
  | .text s :: .sign false :: .word acc :: .comma :: rest => padding .finish acc s rest
  | [.decimal n,.comma,.word "String",.dot,.word "prototype",.dot,.word m,
      .dot,.word "length",.rp]
  | [.decimal n,.comma,.word "String",.dot,.word "prototype",.dot,.word m,
      .dot,.word "length",.rp,.semi] => do
    return .arity (← side m) n
  | _ => none

def syntaxLine : Tokens → Option Item
  | [] => some .trivia
  | [.word "for",.lp,.word "let",.word id,.word "of",.lb,.word "null",.comma,
      .word "undefined",.rb,.rp,.lc] => some (.badThis id)
  | [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.lp,.rp,
      .word "=>",.lc] => some .attempt
  | [.rc,.rp,.semi] => some .endCall
  | [.rc] => some .endBlock
  | [.word "let",.word x,.gt,.word "new",.word "Proxy",.lp,.lc,.rc,.comma,.lc] =>
    some (.proxy x)
  | [.word "get",.lp,.word x,.comma,.word field,.rp,.lc] => some (.get x field)
  | [.word "if",.lp,.word x,.equal true false,.word "Symbol",.dot,.word "toPrimitive",
      .word "||",.word y,.equal true false,.text s,.rp,.word "return",.semi] => do
    guard (s = Assignments.ascii "toString")
    return .absent x y
  | [.word "if",.lp,.word x,.equal true false,.text s,.rp,.word "return",.lp,.rp,
      .word "=>",.decimal n,.semi] => do
    guard (s = Assignments.ascii "valueOf" ∧ n ≤ 9007199254740991)
    return .arrow x n
  | [.word "throw",.text t,.semi] => some (.raises t)
  | [.word "let",.word x,.gt,.text s,.semi] => some (.assign x s)
  | [.word "for",.lp,.word "let",.word i,.gt,.decimal 0,.semi,.word j,.word "<",
      .decimal n,.semi,.word k,.question,.rp,.lc] => do
    guard (i = k)
    return .loop i j n
  | [.word a,.word "+=",.word b,.lb,.word i,.word "%",.word c,.dot,
      .word "length",.rb,.semi] => some (.append a b i c)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: rest => positive rest
  | .word "String" :: ts => do
    let ((x,b),[.semi]) ← borrowed (.word "String"::ts) | none
    return .borrowed x b
  | ts => do
    let (d,[.semi]) ← directCall none ts | none
    return .reject d

def line (s : String) : Option Item := do
  guard (!(bytes s).contains '\n')
  let ts ← StringPaddingLoopScan.initial s.utf8ByteSize s
  guard (RegExpArrowScan.permitted ts)
  syntaxLine (ts.map Lex.Token.kind)

def chunks (s : String) : Option (Array (String × Item)) := do
  let mut out := #[]
  for row in s.splitOn "\n" do
    out := out.push (row,← line row)
  return out

end JsProof.Test262.StringPaddingLoop
