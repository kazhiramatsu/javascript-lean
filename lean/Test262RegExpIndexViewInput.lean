import Test262RegExpIndexViewObserve

/-! Direct non-Unicode literals with the d flag or no flags. Read a
primitive subject or its exact preceding lexical binding. The match
and index-array variables have distinct names in source order. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpIndexView.Parser
open TypedArrayBrands (Tokens Reader)
open Values (Text)
open RegExpIdentity.Parser (localName)

def free (used : List String) :=
  localName ("assert" :: "Array" :: "Object" :: "undefined" :: "__proto__" :: used)

def literal (source : String) (s : Text) : Option Input := do
  let '/' :: xs := bytes source | none
  let body := xs.takeWhile (fun c => c != '/')
  let '/' :: flags := xs.dropWhile (fun c => c != '/') | none
  guard ((flags.isEmpty || flags == ['d']) && !body.isEmpty && body.length ≤ 256)
  let (p,n,[]) ← RegExpSyntax.expression false body.length .empty 0 body | none
  let x : Input := ⟨p,n,!flags.isEmpty,s⟩
  guard (n = p.slots.length && Objects.RegExpTerminal.accepted x.code)
  return x

structure Names where
  result : String
  indices : Option String

def leading : Reader (Option (String × Text))
  | .word "let" :: .word id :: .gt :: .text s :: .semi :: ts => do
    guard (free [] id)
    return (some (id,s),ts)
  | ts => some (none,ts)

def argument : Option (String × Text) → Reader Text
  | none,.text s :: tail => some (s,tail)
  | some (x,s),.word y :: tail => if x = y then some (s,tail) else none
  | _,_ => none

def binding (used : List String) (result : String) (indexed : Bool) : Reader Names
  | .word "let" :: .word id :: .gt :: .word ref :: .dot :: .word "indices" :: .semi :: ts => do
    guard (indexed && free (result :: used) id && result = ref)
    return (⟨result,some id⟩,ts)
  | ts => some (⟨result,none⟩,ts)

def setup (ts : Tokens) : Option (Input × Names × Tokens) := do
  let (arg,.word "let" :: .word name :: .gt :: .word rx :: .dot :: .word "exec" ::
      .lp :: rest) ← leading ts | none
  let used := (arg.map Prod.fst).toList
  guard (free used name)
  let (s,.rp :: .semi :: tail) ← argument arg rest | none
  let x ← literal rx s
  let (names,tail) ← binding used name x.indexed tail
  return (x,names,tail)

end JsProof.Test262.RegExpIndexView.Parser
