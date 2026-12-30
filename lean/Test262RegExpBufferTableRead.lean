import Test262RegExpBufferTableProbe
import Test262RegExpBufferQuantifierRead

/-! Consume complete assertion statements, including effective
arguments and diagnostics. The regular expression scanner treats a
literal as one token and retains the exact trailing flag word. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.RegExpBufferTable
open Objects RegExpBuffer
open Values (Text Number)
open RegExpBufferCall (Built Called Observation verify recognize holder)

abbrev lexAll := RegExpArrowScan.lexAll
abbrev Kinds := List Lex.Kind

def word : Kinds → Option (Word × Kinds)
  | .text s :: t => some (.str s,t)
  | .word "lts" :: t => some (.line,t)
  | .word "desc" :: t => some (.desc,t)
  | .lp :: .word "expected" :: .word "?" :: .text a :: .colon :: .text b :: .rp :: t =>
    some (.choose a b,t)
  | _ => none

def terms : Nat → Kinds → Option (Words × Kinds)
  | 0,_ => none
  | n+1,ts => do
    let (x,t) ← word ts
    match t with
    | .sign false :: next => do
      let (xs,rest) ← terms n next
      return (x :: xs,rest)
    | _ => some ([x],t)

def literal (raw : String) : Option (Text × Text) := do
  let '/' :: cs := bytes raw | none
  let body := cs.takeWhile (· != '/')
  let '/' :: flags := cs.dropWhile (· != '/') | none
  return (body.map Char.toNat,flags.map Char.toNat)

def target : Kinds → Option (Bool × Words × Text × Kinds)
  | .word "new" :: .word "RegExp" :: .lp :: ts => do
    let (expr,.comma :: .text flags :: .rp :: t) ← terms 12 ts | none
    return (false,expr,flags,t)
  | .word raw :: ts => do
    let (body,flags) ← literal raw
    return (true,[.str body],flags,ts)
  | _ => none

def start : Kinds → Option (Option Bool × Kinds)
  | .word "assert" :: .lp :: .bang :: t => some (some false,t)
  | .word "assert" :: .lp :: t => some (some true,t)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: t => some (none,t)
  | _ => none

def want : Option Bool → String → Kinds → Option (Want × Kinds)
  | some b,"test",.rp :: .comma :: t => some (.found b,t)
  | none,"test",.rp :: .comma :: .word "expected" :: .comma :: t => some (.expected,t)
  | none,"exec",.rp :: .lb :: .decimal 0 :: .rb :: .comma :: .text s :: .comma :: t =>
    some (.text s,t)
  | none,"exec",.rp :: .lb :: .decimal 0 :: .rb :: .comma :: .word "lts" ::
      .lb :: .decimal 0 :: .rb :: .comma :: t => some (.unit,t)
  | none,"exec",.rp :: .dot :: .word "index" :: .comma :: .decimal i :: .comma :: t =>
    some (.index i false,t)
  | none,"exec",.rp :: .dot :: .word "index" :: .comma :: .decimal i :: .sign false ::
      .word "lts" :: .dot :: .word "length" :: .comma :: t => some (.index i true,t)
  | _,_,_ => none

def message (ts : Kinds) : Option (Words × Kinds) := do
  let (words,.rp :: .semi :: t) ← terms 16 ts | none
  return (words,t)

def query (ts : Kinds) : Option (Query × Kinds) := do
  let (test,t) ← start ts
  let (direct,source,flags,.dot :: .word method :: .lp :: t) ← target t | none
  let (input,t) ← terms 12 t
  let (claim,t) ← want test method t
  let (msg,rest) ← message t
  return (⟨direct,source,flags,input,claim,msg⟩,rest)

end JsProof.Test262.RegExpBufferTable
