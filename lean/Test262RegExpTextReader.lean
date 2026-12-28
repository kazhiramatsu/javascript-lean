import Test262RegExpTextCall

/-! Shared grammar. Recognize local declarations, the borrowed intrinsic
and every argument in order. No shadowing or implicit additional text.
The regular expression must compile before the syntax is accepted. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 8192
namespace JsProof.Test262.RegExpBorrowedText.Parser
open RegExpTextScan (Tokens Reader)

def clean : List String → Bool
  | [] => true
  | x :: xs => Realm.scriptIdentifier x && x != "arguments" && !xs.contains x && clean xs

def start : Reader Header
  | .basic (.word "const") :: .basic (.word textName) :: .basic .gt :: .basic (.text subject) ::
      .basic .semi :: .basic (.word "function") :: .basic (.word name) :: .basic .lp ::
      .basic (.word arg) :: xs => do
    let (extra,tail) ← match xs with
      | .basic .rp :: .basic .lc :: rest => some (none,rest)
      | .basic .comma :: .basic (.word other) :: .basic .rp :: .basic .lc :: rest =>
        some (some other,rest)
      | _ => none
    let f : Header := ⟨name,textName,subject,arg,extra⟩
    guard (clean f.names)
    return (f,tail)
  | _ => none

def call (symbol : String) (f : Header) : Tokens → Option Tokens
  | .basic (.word "RegExp") :: .basic .dot :: .basic (.word "prototype") :: .basic .lb ::
      .basic (.word "Symbol") :: .basic .dot :: .basic (.word method) :: .basic .rb ::
      .basic .dot :: .basic (.word "call") :: .basic .lp :: .basic (.word a) ::
      .basic .comma :: .basic (.word b) :: xs => do
    guard (a = f.formal ∧ b = f.textName ∧ method = symbol)
    match f.extra,xs with
    | none,.basic .rp :: rest => return rest
    | some name,.basic .comma :: .basic (.word c) :: .basic .rp :: rest => do
      guard (name = c)
      return rest
    | _,_ => none
  | _ => none

def header (symbol : String) (two := false) : Reader Header := fun ts => do
  let (f,.basic (.word "return") :: xs) ← start ts | none
  guard (f.extra.isSome = two)
  let .basic .semi :: .basic .rc :: rest ← call symbol f xs | none
  return (f,rest)

def assertion (method : String) : Tokens → Option Tokens
  | .basic (.word "assert") :: .basic .dot :: .basic (.word name) :: .basic .lp :: xs => do
    guard (name = method)
    return xs
  | _ => none

def args (f : Header) : Reader Literal
  | .basic (.word name) :: .basic .lp :: .literal s flags :: xs => do
    let r : Literal := ⟨s,flags⟩
    guard (name = f.name ∧ (compile r).isSome)
    return (r,xs)
  | _ => none

def singleArg (f : Header) : Reader Literal := fun ts => do
  let (r,.basic .rp :: .basic .comma :: rest) ← args f ts | none
  return (r,rest)

def close : Tokens → Option Tokens
  | .basic .comma :: .basic (.text _) :: .basic .rp :: .basic .semi :: rest
  | .basic .rp :: .basic .semi :: rest => some rest
  | _ => none

def rows (read : Reader α) : Nat → Tokens → Option (List α)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,ts => do
    let (x,rest) ← read ts
    return x :: (← rows read fuel rest)

def scriptOf (decl : Reader Header) (read : Header → Reader α)
    (ts : Tokens) : Option (Script α) := do
  let (f,xs) ← decl ts
  let rs ← rows (read f) xs.length xs
  guard (!rs.isEmpty)
  return ⟨f,rs⟩

end JsProof.Test262.RegExpBorrowedText.Parser
