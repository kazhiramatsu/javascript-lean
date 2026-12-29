import Test262PreventAbruptRun

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.PreventAbrupt
open BoundInvocation (Reader Input)
open JsProof.Test262.Runtime (Tokens)
open PrototypeGuards (consume bool)

abbrev lexAll := BoundInvocation.lexAll

def lines : Tokens → Bool
  | ⟨.arrow,true⟩ :: _ => false
  | ⟨.word "return",_⟩ :: ⟨_,true⟩ :: _
  | ⟨.word "throw",_⟩ :: ⟨_,true⟩ :: _ => false
  | _ :: rest => lines rest
  | [] => true

def response : Reader Response
  | .word "return" :: .word value :: .semi :: ts => do
    return (.returns (← bool value),ts)
  | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .rp :: .semi :: ts =>
    some (.raises,ts)
  | _ => none

def error : String → Option Expected
  | "TypeError" => some .typeError
  | "Test262Error" => some .harness
  | _ => none

def mutation : String → Option Objects.Integrity.Mutation
  | "freeze" => some (.set .frozen)
  | "seal" => some (.set .sealed)
  | "preventExtensions" => some .prevent
  | _ => none

def localName (x : String) : Bool :=
  BoundInvocation.identifier x && !["Proxy","Object","Reflect","TypeError",
    "Test262Error","Symbol","assert"].contains x

def decode : Input → Option Program
  | .word decl :: .word id :: .eq :: ts => do
    guard ((decl == "var" || decl == "const") && localName id)
    let before ← consume [.word "new",.word "Proxy",.lp,.lc,.rc,.comma,.lc,
      .word "preventExtensions"] ts
    let body ← match before with
      | .colon :: .word "function" :: rest => some rest
      | .lp :: rest => some (.lp :: rest)
      | _ => none
    let (reply,.rc :: rest) ← response (← consume [.lp,.rp,.lc] body) | none
    let after := match rest with | .comma :: tail => tail | _ => rest
    let .word kind :: .comma :: callback ← consume [.rc,.rp,.semi,.word "assert",.dot,
      .word "throws",.lp] after | none
    let .word method :: tail ← (match callback with
      | .lp :: .rp :: .arrow :: .lc :: .word "Object" :: .dot :: xs
      | .word "function" :: .lp :: .rp :: .lc :: .word "Object" :: .dot :: xs => some xs
      | _ => none) | none
    let [] ← consume [.lp,.word id,.rp,.semi,.rc,.rp,.semi] tail | none
    return ⟨reply,← mutation method,← error kind⟩
  | _ => none

def parse (ts : Tokens) : Option Program := do
  guard (lines ts)
  decode (ts.map Runtime.Token.lexeme)

theorem parsed {ts p} (ok : parse ts = some p) :
    lines ts = true ∧ decode (ts.map Runtime.Token.lexeme) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.PreventAbrupt
