import Test262TypedArrayIndexQuery
import Test262TypedArrayDetachSyntax

/-! The only admitted writes to prototypes are the fresh properties
parsed before the callback. A descriptor binding is observed on the
same heap as its initialization. The optional detach excludes shared,
non-passthrough and externally accessible storage. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000

namespace JsProof.Test262.TypedArrayIndex
open TypedArrayBrands (Reader Tokens)
open TypedArrayFamily (Family)
open TypedArrayDetach.Parser (declaration distinct start)

namespace Parser

def allocation (family : Family) (factory : String) (maker : Option String)
    (ts : Tokens) : Option ((String × Option String × List Values.Datum) × Tokens) := do
  let (label,xs) ← declaration ts
  match xs with
  | .word "new" :: .word "SharedArrayBuffer" :: .lp :: .word kind :: .dot ::
    .word "BYTES_PER_ELEMENT" :: .word "*" :: .decimal n :: .rp :: .semi :: xs =>
    guard (maker.isNone && kind == factory)
    let (name,.word "new" :: .word c :: .lp :: .word b :: .rp :: .semi ::
        .word dst :: .dot :: .word "set" :: .lp :: .lb :: xs) ← declaration xs | none
    let (data,.rp :: .semi :: tail) ← cells family 8 xs | none
    guard (c == factory && b == label && dst == name && n == data.length)
    return ((name,some label,data),tail)
  | xs =>
    let (data,tail) ← ctor family factory maker xs
    return ((label,none,data),tail)

def detach (name : String) : Reader Bool
  | .word "$DETACHBUFFER" :: .lp :: .word src :: .dot :: .word "buffer" :: .rp ::
    .semi :: tail => if src == name then some (true,tail) else none
  | xs => some (false,xs)

end Parser

def readProgram (ts : Tokens) : Option Program := do
  let ((ops,names),xs) ← Parser.globals ts
  let ((family,factory,maker),xs) ← start xs
  guard (family == .numeric || family == .big)
  let ((name,sab,data),xs) ← Parser.allocation family factory maker xs
  let (off,xs) ← Parser.detach name xs
  guard (!(off && (sab.isSome || maker.isSome)))
  let (locals,xs) ← Parser.bindings name (xs.length+1) xs
  let (qs,tail) ← Parser.assertions name locals (xs.length+1) xs
  guard (!qs.isEmpty && Parser.finish maker.isSome tail)
  guard (distinct ([factory,name] ++ maker.toList ++ sab.toList ++ names ++ locals.map Prod.fst))
  guard (locals.all (fun pair => qs.any (fun q => decide (q.key = pair.2))))
  return ⟨ops,⟨family,maker.isSome,sab.isSome,off,data⟩,qs⟩

def parse (ts : Lex.Tokens) := readProgram (ts.map Lex.Token.kind)

end JsProof.Test262.TypedArrayIndex
