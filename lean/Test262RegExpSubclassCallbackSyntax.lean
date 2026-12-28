import Test262RegExpSubclassCallbackLoop

/-! A lexical closure over val and the outer mutable calls binding.
All references are fixed by the surrounding declarations. The
callback logs this and the complete spread of its rest parameter. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpSubclassCallback.Parser
open RegExpSubclass.Syntax (Tokens Reader)
open Values (Text)

def binding : Tokens → Option Tokens
  | .word "const" :: .word "t" :: .gt :: .lp :: .word "function" ::
      .lp :: .rp :: .lc :: .word "return" :: .word "this" :: .semi :: .rc ::
      .rp :: .lp :: .rp :: .semi :: .word "let" :: .word "calls" :: .semi :: ts => some ts
  | _ => none

def closure : Tokens → Option Tokens
  | .word "function" :: .word "getFn" :: .lp :: .word "val" :: .rp :: .lc ::
      .word "return" :: .word "function" :: .word "replaceValueFn" ::
      .lp :: .word "..." :: .word "args" :: .rp :: .lc :: ts => some ts
  | _ => none

def log : Tokens → Option Tokens
  | .word "calls" :: .dot :: .word "push" :: .lp :: .lb ::
      .word "this" :: .comma :: .word "..." :: .word "args" :: .rb :: .rp :: .semi ::
      .word "return" :: .word "val" :: .semi :: .rc :: .semi :: .rc :: ts => some ts
  | _ => none

def loop (expected : String) : Tokens → Option Tokens
  | .word "for" :: .lp :: .word "const" :: .lb :: .word "reStr" :: .comma ::
      .word "thisValue" :: .comma :: .word "replaceValue" :: .comma ::
      .word "expected" :: .rb :: .word "of" :: .word got :: .rp :: .lc :: ts =>
    if got = expected then some ts else none
  | _ => none

def flags : Reader Text
  | .word "const" :: .word "searchValue" :: .gt :: .word "new" :: .word "RE" ::
    .lp :: .word "reStr" :: .comma :: .text f :: .rp :: .semi :: ts =>
    if f.all (fun x => [103,105,109,115,121].contains x) then some (f,ts) else none
  | _ => none

def create : Tokens → Option Tokens
  | .word "const" :: .word "replaceFn" :: .gt :: .word "getFn" ::
    .lp :: .word "replaceValue" :: .rp :: .semi :: .word "const" ::
    .word "obj" :: .gt :: .word "new" :: .word "String" ::
    .lp :: .word "thisValue" :: .rp :: .semi :: ts => some ts
  | _ => none

def invoke : Tokens → Option Tokens
  | .word "calls" :: .gt :: .lb :: .rb :: .semi ::
      .word "const" :: .word "actual" :: .gt :: .word "obj" :: .dot ::
      .word "replaceAll" :: .lp :: .word "searchValue" :: .comma ::
      .word "replaceFn" :: .rp :: .semi :: xs => some xs
  | _ => none

def message (flags : Text) : Tokens → Option Tokens
  | .word "const" :: .word "message" :: .gt :: .word "`" :: .text chars :: .semi :: ts =>
    let a := RegExpSubclass.ascii "sample ${count}: '${thisValue}'.replaceAll(/${reStr}/"
    let b := RegExpSubclass.ascii ", () => '${replaceValue}')"
    if chars = a ++ flags ++ b then some ts else none
  | _ => none

def first : Tokens → Option Tokens
  | .word "count" :: .gt :: .decimal 0 :: .semi :: ts => some ts
  | _ => none

end JsProof.Test262.RegExpSubclassCallback.Parser
