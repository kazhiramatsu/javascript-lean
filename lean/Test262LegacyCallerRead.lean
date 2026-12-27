import Test262LegacyCallerState

/-! Two ordinary declarations share a single boolean. Reject any
collision of a declaration, formal, detached reference or result binding
that would redirect an access. Both caller reads are required. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.LegacyCaller
open Objects DescriptorScripts

namespace Read
open DescriptorScripts.Parser

structure Names where
  out : String
  parent : String
  child : String
  flag : String

def Names.fresh (s : Names) (x : String) : Bool :=
  localName x && x != s.out && x != s.parent && x != s.child && x != s.flag

def valid (x y z w : String) : Bool :=
  localName x && localName y && localName z && localName w &&
  x != y && x != z && x != w && y != z && y != w && z != w

def booleanLiteral : Reader Bool
  | .word "true" :: rest => some (true,rest)
  | .word "false" :: rest => some (false,rest)
  | _ => none

def write (out : String) : Reader Bool
  | .word x :: .gt :: rest => do
    guard (x == out)
    let (b,.semi :: .rc :: more) ← booleanLiteral rest | none
    return (b,more)
  | _ => none

def thenBranch (out fn flag : String) : Reader (Names × Bool)
  | .word "if" :: .lp :: .word id :: .bang :: .gt :: .gt :: .word "true" :: .rp ::
    .lc :: xs => do
    let .word g :: .lp :: .rp :: .semi :: .rc :: .word "else" :: .lc :: tail := xs | none
    guard (id == flag && valid out fn g flag)
    let (effect,.rc :: rest) ← write out tail | none
    return ((⟨out,fn,g,flag⟩,effect),rest)
  | _ => none

def parent (out : String) : Reader (Names × Bool)
  | .word "function" :: .word f :: .lp :: .word flag :: .rp :: .lc :: rest =>
    thenBranch out f flag rest
  | _ => none

def query : Tokens → Option Tokens
  | .word "arguments" :: .dot :: .word "callee" :: .dot :: .word "caller" :: rest => some rest
  | _ => none

def callForm (names : Names) : Reader Form
  | .word "var" :: .word x :: .gt :: xs => do
    guard (names.fresh x)
    let .semi :: .word y :: more ← query xs | none
    guard (y == x)
    return (.detached,more)
  | xs => do return (.reference,← query xs)

def branch (names : Names) (ts : Tokens) : Option ((Bool × Form × Bool) × Tokens) := do
  let .gt :: .gt :: .gt :: .word "undefined" :: .rp :: .lc :: body ← query ts | none
  let (fallback,.word "else" :: .lc :: tail) ← write names.out body | none
  let (form,.lp :: args) ← callForm names tail | none
  let (given,.rp :: .semi :: .rc :: .rc :: rest) ← booleanLiteral args | none
  return ((fallback,form,given),rest)

def child (names : Names) : Reader (Bool × Form × Bool)
  | .word "function" :: .word g :: .lp :: .rp :: .lc :: .word "if" :: .lp :: rest => do
    guard (names.child == g)
    branch names rest
  | _ => none

def complete (names : Names) : Tokens → Bool
  | .word f :: .lp :: .rp :: .semi :: .word "assert" :: .lp :: .word x :: tail =>
    names.parent == f && names.out == x && match tail with
      | [.comma,.text _,.rp,.semi] | [.rp,.semi] => true
      | _ => false
  | _ => false

end Read

def parseProgram (ts : Lex.Tokens) : Option Program := do
  guard (contiguous ts)
  let .word "var" :: .word out :: .gt :: more := ts.map Lex.Token.kind | none
  let (seed,.semi :: body) ← Read.booleanLiteral more | none
  let ((names,assign),rest) ← Read.parent out body
  let ((fallback,form,given),last) ← Read.child names rest
  guard (Read.complete names last)
  return ⟨form,seed,fallback,given,assign⟩

end JsProof.Test262.LegacyCaller
