import Test262StringFrameCallsRun
import Test262RegExpUnicodeScan

/-! Only fully consumed declarations and calls. Restrict local initializers,
receivers and arguments to earlier bindings, primitive literals and plain
empty objects. This rules out closure escape and reads of hoisted variables
before their initialization. Intrinsic and harness names cannot be bound. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

namespace JsProof.Test262.StringFrameCalls
open StringScripts (World)
open StringPosition (library)
open TypedArrayBrands (Reader Tokens)
open StringScripts (Argument Statement)
open StringScripts.Parser (Scope)

def simple : Argument → Bool
  | .simple (.atom (.datum _)) | .simple (.bare false) | .name _ => true
  | _ => false

def clause (env : Scope) : Reader (Scope × Statement)
  | .word "var" :: .word x :: .gt :: tail => do
    guard (env.safe x)
    let (v,.semi :: next) ← StringScripts.Parser.argument env tail | none
    guard (simple v)
    return ((env.bind x true,.bind x true v),next)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: tail => do
    let (s,next) ← StringScripts.Parser.same library env tail
    let .invoke _ _ r args (.same _) := s | none
    guard (simple r && args.all simple)
    return ((env,s),next)
  | _ => none

def statements : Nat → Scope → Reader StringScripts.Program
  | 0,_ => fun _ => none
  | n+1,env => fun ts => do
    if let .rc :: tail := ts then return ([],tail)
    let ((next,s),rest) ← clause env ts
    let (ss,tail) ← statements n next rest
    return (s :: ss,tail)

def declarations : Nat → List Decl → Reader (List Decl)
  | 0,_ => fun _ => none
  | n+1,ds => fun ts => do
    if let .word "function" :: .word x :: .lp :: .rp :: .lc :: rest := ts then
      guard (Realm.scriptIdentifier x && (resolve ds x).isNone)
      let (body,tail) ← statements n {} rest
      guard (StringScripts.calls body)
      return ← declarations n (⟨x,body⟩ :: ds) tail
    return (ds.reverse,ts)

def invocations (ds : List Decl) : Nat → Tokens → Option (List String)
  | _,[] => some []
  | n+1,.word x :: .lp :: .rp :: .semi :: tail => do
    guard ((resolve ds x).isSome)
    return x :: (← invocations ds n tail)
  | _,_ => none

abbrev lexAll := RegExpUnicodeScan.lexAll

def parse (ts : Lex.Tokens) : Option Program := do
  let (ds,tail) ← declarations ts.length [] (ts.map Lex.Token.kind)
  guard (!ds.isEmpty)
  let xs ← invocations ds ts.length tail
  guard (ds.all (fun f => xs.contains f.name))
  return ⟨ds,xs⟩

end JsProof.Test262.StringFrameCalls
