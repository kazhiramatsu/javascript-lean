import Test262StringIteratorForeignDeep
import Test262RegExpArrowScan

/-! A fixed indirect eval payload and two fully consumed functions.
Both function names and local iterator references are resolved. The
first arrow may not cross a line terminator before its arrow token.
The second assertion may omit its semicolon before the closing brace. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.StringIteratorForeign
open Objects
open Objects.Strings.Iteration
open StringIteration (initial Frame install start observed)
open StringScripts (World getter)
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)

def payload : String := "\"x\"[Symbol.iterator]()"
def input : Text := [120]

def literal : Reader Text
  | .text s :: .lb :: .word "Symbol" :: .dot :: .word "iterator" :: .rb ::
    .lp :: .rp :: tail => some (s,tail)
  | _ => none

def indirect (arg : Text) : Prop :=
  arg = Assignments.ascii payload ∧
    ∃ ts, RegExpArrowScan.lexAll payload = .ok ts ∧ literal (ts.map Lex.Token.kind) = some (input,[])

theorem pinned (ok : arg = Assignments.ascii payload) : indirect arg :=
  ⟨ok,_,rfl,rfl⟩

structure Program where
  firstText : Text
  nextText : Text
  code : Text
  value : Text
  done : Bool
  deriving Repr, Lean.ToExpr

def beginFunction : Reader (String × String × Text)
  | .word "function" :: .word fn :: .lp :: .rp :: .lc :: .word "var" :: .word id :: .gt :: ts => do
    guard (Realm.scriptIdentifier fn && Realm.scriptIdentifier id && fn != id)
    let (s,.semi :: tail) ← literal ts | none
    return ((fn,id,s),tail)
  | _ => none

def finish (fn : String) : Tokens → Option Tokens
  | .semi :: .rc :: .word name :: .lp :: .rp :: .semi :: rest
  | .rc :: .word name :: .lp :: .rp :: .semi :: rest => do
    guard (fn = name)
    return rest
  | _ => none

def callee (id : String) : Tokens → Option Tokens
  | .word used :: .dot :: .word "next" :: .dot :: .word "call" :: .lp :: rest => do
    guard (used = id)
    return rest
  | _ => none

def prototypeCheck (id : String) : Tokens → Option Tokens
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "TypeError" :: .comma ::
    .lp :: .rp :: .word "=>" :: rest => do
    let .word "Object" :: .dot :: .word "getPrototypeOf" :: .lp :: .word target ::
        .rp :: .rp :: tail ← callee id rest | none
    guard (target = id)
    match tail with
    | .comma :: .text _ :: .rp :: xs | .rp :: xs => return xs
    | _ => none
  | _ => none

def evaluate : Reader Text
  | .word "$262" :: .dot :: .word "createRealm" :: .lp :: .rp :: .dot :: .word "global" ::
    .dot :: .word "eval" :: .lp :: .text arg :: .rp :: tail => do
    guard (arg = Assignments.ascii payload)
    return (arg,tail)
  | _ => none

def foreignCheck (id : String) : Reader (Text × Text × Bool)
  | .word "assert" :: .dot :: .word "deepEqual" :: .lp :: ts => do
    let (arg,.rp :: .comma :: .lc :: rest) ← evaluate (← callee id ts) | none
    let .word "value" :: .colon :: .text text :: .comma :: .word "done" :: .colon ::
        .word done :: .rc :: .rp :: tail := rest | none
    guard (done = "true" ∨ done = "false")
    return ((arg,text,done == "true"),tail)
  | _ => none

abbrev lexAll := RegExpArrowScan.lexAll

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let ((f,i,s),tail) ← beginFunction (ts.map Lex.Token.kind)
  let next ← finish f (← prototypeCheck i tail)
  let ((g,j,t),more) ← beginFunction next
  guard (f ≠ g)
  let ((arg,v,b),last) ← foreignCheck j more
  let [] ← finish g last | none
  return ⟨s,t,arg,v,b⟩

end JsProof.Test262.StringIteratorForeign
