import Test262CallMemberSyntax

/-!
Parse the entire non-callable member probe. The trailing Test262Error statement must be well-formed even though a successful test never runs it. Automatic semicolon insertion after a variable initializer requires a line terminator or an explicit semicolon.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallMember
open Values (Text Datum)
open Objects (Key ObjectId Heap Descriptor Object Outcome)
open Objects.CallSequence (Argument Action Target dispatch reference member single)
open GeneratorMeta (num str key ascii fn unpack repack)
open LiteralMethod (Probe fresh globalId)

namespace Read
open LiteralMethod.Read (take number same whole arrowless close text)

def separator : Tokens → Option Tokens
  | ⟨.semi,_⟩::t => some t
  | ⟨tok,true⟩::t => some (⟨tok,true⟩::t)
  | _ => none

def foo (t : Tokens) : Option (Option Definition × Tokens) := do
  match t with
  | ⟨.word "var",_⟩::⟨.word "fooCalled",_⟩::t =>
    let t ← take [.eq,.word "false",.semi] t
    let (format,t) ← match t with
      | ⟨.word "function",_⟩::⟨.word "foo",_⟩::t => some (Definition.decl,t)
      | _ => do pure (.expr,← take [.word "var",.word "foo",.eq,.word "function"] t)
    let t ← take [.lp,.rp,.lc,.word "fooCalled",.eq,.word "true",.semi,.rc] t
    pure (some format,← if format = .expr then separator t else some t)
  | _ => some (none,t)

def setup (t : Tokens) : Option (Bool × Option Nat × Tokens) := do
  match t with
  | ⟨.word "var",_⟩::t =>
    let t ← take [.word "o",.eq,.lc,.rc,.semi] t
    match t with
    | ⟨.word "Object",_⟩::t =>
      let t ← take [.dot,.word "defineProperty",.lp,.word "o",.comma,.str (ascii "bar"),.comma,
        .lc,.word "get",.colon,.word "function",.lp,.rp,.lc] t
      let t ← take [.word "this",.dot,.word "barGetter",.eq,.word "true",.semi] t
      let (n,t) ← number (← arrowless t)
      let t ← take [.semi,.rc,.comma,.word "set",.colon,.word "function",.lp,.word "x",.rp,.lc] t
      let t ← take [.word "this",.dot,.word "barSetter",.eq,.word "true",.semi,.rc,.rc,.rp,.semi] t
      pure (true,some n,t)
    | _ => some (true,none,t)
  | _ => some (false,none,t)

def expected : Tokens → Option (Option Bool × Tokens)
  | ⟨.word "true",_⟩::t => some (some true,t)
  | ⟨.word "false",_⟩::t => some (some false,t)
  | ⟨.word "undefined",_⟩::t => some (none,t)
  | _ => none

def mark (name : String) (t : Tokens) : Option (Option Bool × Tokens) := do
  let (v,t) ← expected (← take [.word "o",.dot,.word name,.comma] (← same t))
  pure (v,← close t)

def callback (t : Tokens) : Option (Option Text × Request × Tokens) := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .word "function",.lp,.rp,.lc] t
  let (inner,request,t) ← statement t
  let ⟨.word "new",false⟩::t ← take [.word "throw"] t | none
  let (_,t) ← text (← take [.word "Test262Error",.lp] t)
  pure (inner,request,← take [.rp,.semi,.rc,.rp,.semi] t)

def program (t : Tokens) : Option Program := do
  let (foo,t) ← foo t
  let (obj,accessor,t) ← setup t
  let (direct,request,t) ← callback t
  let (called,t) ← if foo.isSome then do
      let (some v,t) ← expected (← take [.word "fooCalled",.comma] (← same t)) | none
      pure (some v,← close t)
    else pure (none,t)
  let (marks,t) ← if accessor.isSome then do
      let (getter,t) ← mark "barGetter" t
      let (setter,t) ← mark "barSetter" t
      pure (some (getter,setter),t)
    else pure (none,t)
  guard (foo.isSome || accessor.isSome)
  guard (request.site = .outer || obj)
  match request.arg with
  | .foo => guard foo.isSome
  | .getter _ => guard accessor.isSome
  whole ⟨foo,obj,accessor,direct,request,called,marks⟩ t
end Read

def parse := Read.program

end JsProof.Test262.CallMember
