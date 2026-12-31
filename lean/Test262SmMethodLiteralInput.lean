import Test262SmMethodLiteralFault

/-!
Parse each argument group and the contiguous strict-inequality token. Preserve line terminators at restricted returns and statement boundaries. The only indexed argument projection has a nonnegative array-index literal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmMethodLiteral
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held same endCheck dataFn dataFn_iff)
open SmSuperSpread (number cls method method_iff)
open SmClassPrototype (verify verify_iff)

def neToken := Lexeme.word "#!=="

def piece (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '!','='::'='::more => some (.symbol neToken,more)
  | _,_ => SmStrictRebind.piece line c cs

def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩
abbrev lex := SmScanner.lex scheme

abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def literal : Reader V
  | ⟨.str s,_⟩::ts => some (.primitive (.text s),ts)
  | ⟨.word "true",_⟩::ts => some (flag true,ts)
  | ⟨.word "false",_⟩::ts => some (flag false,ts)
  | ⟨.word "undefined",_⟩::ts => some (.undef,ts)
  | ts => do
    let (n,ts) ← number ts
    pure (num n,ts)

def expectation (atSite : Site) (k : Key) (q : Query) (ts : Tokens) :
    Option (Command × Tokens) := do
  let (v,ts) ← literal (← take [.comma] ts)
  pure (.test atSite k q v,← endCheck ts)

def parameters (ts : Tokens) : Option (Nat × Tokens) := do
  if let some t := take [.rp] ts then return (0,t)
  let t ← take [.word "c"] ts
  if let some u := take [.rp] t then return (1,u)
  pure (2,← take [.comma,.word "d",.rp] t)

def arguments (ts : Tokens) : Option (List V × Tokens) := do
  if let some t := take [.rp] ts then return ([],t)
  let (v,t) ← literal ts
  if let some u := take [.rp] t then return ([v],u)
  let (w,t) ← literal (← take [.comma] t)
  pure ([v,w],← take [.rp] t)

def selection (t : Tokens) : Option (Option Key × Tokens) := do
  if let some u := take [.dot,.word "length"] t then return (some Assign.lengthKey,u)
  if let some u := take [.lb] t then
    let (n,u) ← number u
    guard (n < Arrays.maxLength)
    return (some (Assign.indexKey n),← take [.rb] u)
  pure (none,t)

def define (name : String) (b : Body) (kind : Form := .method) : Command :=
  .define (key name) (.callable kind name b)

def argCase (ts : Tokens) : Option (Slice × Tokens) := do
  let (n,t) ← parameters (← take [.word "b",.eq,.lc,.word "a",.lp] ts)
  let t ← tight (← take [.lc,.word "return"] t)
  let (b,t) ← if let some u := take [.word "arguments"] t then
      pure (Body.actual n,u)
    else do
      guard (n = 0)
      let (x,t) ← literal t
      pure (.constant x,t)
  let t ← finish (← take [.rc,.rc] (← finish t))
  let (args,t) ← arguments (← take [.word "b",.dot,.word "a",.lp] (← same t))
  let (part,t) ← selection t
  match b,part with
  | .actual _,some _ | .constant _,none => pure ()
  | _,_ => failure
  let (q,t) ← expectation .here (key "a") (.invoke args part) t
  pure ([define "a" b,q],t)

def argCases : Nat → Reader (List Slice)
  | 0,t => some ([],t)
  | n+1,t => do
    let (row,u) ← argCase t
    let (tail,v) ← argCases n u
    pure (row::tail,v)

def returns (ts : Tokens) : Option (V × Tokens) := do
  let (v,t) ← literal (← tight (← take [.lp,.rp,.lc,.word "return"] ts))
  pure (v,← take [.rc] (← finish t))

def test (name k : String) (q : Query) (t : Tokens) : Option (Command × Tokens) := do
  let u ← take [.word name,.dot,.word k] (← same t)
  match q with
  | .invoke [] none => expectation .here (key k) q (← take [.lp,.rp] u)
  | .read => expectation .here (key k) q u
  | _ => failure

def mix (t : Tokens) : Option (Slice × Tokens) := do
  let t ← take [.word "var",.word "c",.eq,.str (ascii "d"),.semi,
    .word "b",.eq,.lc,.word "a",.colon] t
  let (a,t) ← literal t
  let (d,t) ← literal (← take [.comma,.lb,.word "c",.rb,.colon] t)
  let (e,t) ← returns (← take [.comma,.word "e"] t)
  let (g,t) ← returns (← take [.comma,.word "get",.word "f"] t)
  let (w,t) ← literal (← take [.comma,.word "set",.word "f",.lp,.word "g",.rp,
    .lc,.word "this",.dot,.word "h",.eq] t)
  let t ← finish (← take [.rc,.rc] (← finish t))
  let (qa,t) ← test "b" "a" .read t
  let (qd,t) ← test "b" "d" .read t
  let (qe,t) ← test "b" "e" (.invoke [] none) t
  let (qg,t) ← test "b" "f" .read t
  let (n,t) ← number (← take [.word "b",.dot,.word "h",neToken] (← same t))
  let (q0,t) ← expectation .here (key "h") (.different n) t
  let (x,t) ← literal (← take [.word "b",.dot,.word "f",.eq] t)
  let (q1,t) ← test "b" "h" .read (← finish t)
  pure ([.define (key "a") (.value a),.define (key "d") (.value d),define "e" (.constant e),
    define "f" (.constant g) .getter,define "f" (.write w) .setter,
    qa,qd,qe,qg,q0,.assign (key "f") x,q1],t)

end JsProof.Test262.SmMethodLiteral
