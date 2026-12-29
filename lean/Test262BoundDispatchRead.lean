import Test262BoundDispatchRun

/-! The reader requires the wrapper reference, the name read by the
target and the relay call site to agree. No inner name can rebind a
global, harness, relay, target or wrapper name. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.BoundDispatch
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input Reader)
open Values (Datum)

abbrev lexAll := BoundInvocation.lexAll

def lines : Tokens → Bool
  | ⟨.word "return",_⟩ :: ⟨_,true⟩ :: _
  | ⟨.word "throw",_⟩ :: ⟨_,true⟩ :: _ => false
  | _ :: rest => lines rest
  | [] => true

def restrictedKey : String → Option Objects.BoundProperties.Restricted
  | "arguments" => some .arguments
  | "caller" => some .caller
  | _ => none

def expected : String → Option Expected
  | "TypeError" => some .typeError
  | "Test262Error" => some .testError
  | _ => none

def invoked (name : String) : Reader (List Datum)
  | .word x :: .lp :: ts => do
    guard (name == x)
    let (args,.semi :: tail) ← BoundInvocation.arguments ts | none
    return (args,tail)
  | _ => none

def lastCall (name : String) : Input → Option (List Datum × Expected)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word error :: .comma ::
    .word "function" :: .lp :: .rp :: .lc :: ts => do
    let (args,.rc :: tail) ← invoked name ts | none
    match tail with
    | [.rp,.semi] | [.comma,.str _,.rp,.semi] => return (args,← expected error)
    | _ => none
  | ts => do
    let (args,[]) ← invoked name ts | none
    return (args,.normal)

def relay (target : String) : Input → Option Program
  | .word "return" :: .word captured :: .dot :: .word key :: .semi :: .rc ::
    .word "var" :: .word name :: .eq :: .word bound :: .dot :: .word "bind" :: .lp ::
    .lc :: .rc :: .rp :: .semi :: .word "function" :: .word helper :: .lp :: .rp :: .lc ::
    .word "return" :: ts => do
    guard (target == bound && captured == name && BoundInvocation.distinct [target,name,helper])
    let (xs,.rc :: tail) ← invoked name ts | none
    let ([],want) ← lastCall helper tail | none
    return .relay target name (← restrictedKey key) xs want
  | _ => none

def empty (target : String) : Input → Option Program
  | .word fn :: .dot :: .word "bind" :: .lp :: ts => do
    guard (fn == target && BoundInvocation.identifier target)
    let (xs,[.semi]) ← BoundInvocation.arguments ts | none
    return .discard target xs
  | .word "var" :: .word name :: .eq :: .word fn :: .dot :: .word "bind" :: .lp :: ts => do
    guard (fn == target && BoundInvocation.distinct [target,name])
    let (xs,.semi :: .word changed :: .dot :: .word "apply" :: .eq :: .word "function" ::
      .lp :: .rp :: .lc :: .word "throw" :: .word "new" :: .word "Test262Error" :: .lp ::
      .str _ :: .rp :: .semi :: .rc :: .semi :: tail) ← BoundInvocation.arguments ts | none
    guard (changed == target)
    let (ys,want) ← lastCall name tail
    return .shadow target name xs ys want
  | _ => none

def decode : Input → Option Program
  | .word "function" :: .word fn :: .lp :: .rp :: .lc :: .rc :: tail => empty fn tail
  | .word "function" :: .word fn :: .lp :: .rp :: .lc :: tail => relay fn tail
  | _ => none

def parse (ts : Tokens) : Option Program := do
  guard (lines ts)
  decode (ts.map Runtime.Token.lexeme)

theorem parsed {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    lines ts = true ∧ decode (ts.map Runtime.Token.lexeme) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.BoundDispatch
