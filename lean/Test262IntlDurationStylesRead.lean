import Test262IntlDurationStylesSyntax

/-!
Read through the final semicolon or the closing brace of the last loop.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationStyles
open Values Objects


open PromiseMethod (take)
open Read

def parse : Tokens → Option Program
  | s@(⟨.word "let",_⟩::_) => do
    let [] ← take Read.conflict s | none
    return .conflict
  | s@(⟨.word "for",_⟩::_) => do
    let [] ← take Read.defaults s | none
    return .defaults
  | ⟨.word "const",_⟩::ts => do
    let t ← take [.word "validOptions",.eq,.lb] ts
    let (xs,t) ← items number 64 t
    let t ← take [.semi,.word "for",.lp,.word "const",.word "fractionalDigits",.word "of",
      .word "validOptions",.rp,.lc,.word "const",.word "obj",.eq] t
    let t ← take (opening ++ [lit "en",.comma,.lc,.word "fractionalDigits",.rc,.rp,.semi]) t
    let [] ← take (assertion ++ [.word "obj"] ++ result ++ [.dot,.word "fractionalDigits",
      .comma,.word "fractionalDigits",.comma,.word "#digits",.rp,.semi,.rc]) t | none
    return .digits xs
  | ⟨.word "assert",_⟩::ts => do
    let t ← take [.dot,.word "compareArray",.lp,.word "Object",.dot,.word "keys",.lp,.lp] ts
    let t ← take (opening ++ [.rp,.rp] ++ result ++ [.rp,.comma,.lb]) t
    let (xs,t) ← items name 32 t
    let [] ← take [.rp,.semi] t | none
    return .keys xs
  | _ => none
end JsProof.Test262.IntlDurationStyles
