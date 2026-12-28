import Test262ComputedOrderSyntax

/-!
Only the identifier ID may be called in a name. Declaration bodies and ASI-sensitive returns and yields are checked before any evaluation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedOrder
open Values (Text Datum Number)
open Objects
open Classes.WithComputed (Prim constantBody putMethod keyOf applyAccess)

namespace Read

def take : List Tag → Tokens → Option Tokens
  | [],ts => some ts
  | k::ks,t::ts => if k = t.kind then take ks ts else none
  | _,_ => none

def sameLine : Tokens → Bool
  | t::_ => !t.line
  | _ => false

def number : Tokens → Option (Nat × Tokens)
  | ⟨.natural n,_⟩::t => some (n,t)
  | _ => none

def text : Tokens → Option (Text × Tokens)
  | ⟨.text s,_⟩::t => some (s,t)
  | _ => none

def prelude (ts : Tokens) : Option (Env × Tokens) := do
  let (identity,t) ← match ts with
    | ⟨.word "function",_⟩::t => do
      let t ← take [.word "ID",.lp,.word "x",.rp,.lc,.word "return"] t
      guard (sameLine t)
      pure (true,← take [.word "x",.semi,.rc] t)
    | _ => some (false,ts)
  let (symbols,t) ← match t with
    | ⟨.word "var",_⟩::⟨.word "sym1",_⟩::t => do
      let t ← take [.assign,.word "Symbol",.lp,.rp,.semi,
        .word "var",.word "sym2",.assign,.word "Symbol",.lp,.rp,.semi] t
      pure (true,t)
    | _ => some (false,t)
  pure (⟨identity,symbols⟩,t)

def atom : Tokens → Option (Atom × Tokens)
  | ⟨.natural n,_⟩::t => some (.number n,t)
  | ⟨.text s,_⟩::t => some (.text s,t)
  | ⟨.word "sym1",_⟩::t => some (.symbol false,t)
  | ⟨.word "sym2",_⟩::t => some (.symbol true,t)
  | _ => none

def plain : Tokens → Option (Atom × Tokens)
  | ⟨.word s,_⟩::t => some (.text ((bytes s).map Char.toNat),t)
  | _ => none

def name : Tokens → Option (Expr × Tokens)
  | ⟨.lb,_⟩::⟨.word "ID",_⟩::t => do
    let (v,t) ← atom (← take [.lp] t)
    pure (⟨v,true⟩,← take [.rp,.rb] t)
  | ⟨.lb,_⟩::t => do
    let (v,t) ← atom t
    pure (⟨v,false⟩,← take [.rb] t)
  | ts => do
    let (v,t) ← plain ts
    pure (⟨v,false⟩,t)

def target : Tokens → Option (Site × Tokens)
  | ⟨.word "class",_⟩::t => do
    let t ← take [.word "C",.lc] t
    match t with
    | ⟨.word "static",_⟩::_ => pure (.staticClass,t)
    | _ => pure (.instance,t)
  | ts => do pure (.literal,← take [.word "var",.word "object",.assign,.lc] ts)

def generatorBody (ts : Tokens) : Option (ValueDef × Tokens) := do
  let t ← take [.lp,.rp,.lc,.word "yield"] ts
  guard (sameLine t)
  let (a,t) ← number t
  let t ← take [.semi,.word "yield"] t
  guard (sameLine t)
  let (b,t) ← number t
  pure (.generator a b,← take [.semi,.rc] t)

def regularBody (s : Site) : Tokens → Option (ValueDef × Tokens)
  | ⟨.colon,_⟩::t => do
    guard (s = .literal)
    let (v,t) ← text t
    pure (.data v,t)
  | ts => do
    let t ← take [.lp,.rp,.lc,.word "return"] ts
    guard (sameLine t)
    let (v,t) ← text t
    pure (.method v,← take [.semi,.rc] t <|> take [.rc] t)

def item (s : Site) (ts : Tokens) : Option (Item × Tokens) := do
  let t ← if s = .staticClass then take [.word "static"] ts else some ts
  match t with
  | ⟨.binary .multiply,_⟩::t => do
    let (k,t) ← name t
    let (v,t) ← generatorBody t
    pure (⟨k,v⟩,t)
  | _ => do
    let (k,t) ← name t
    let (v,t) ← regularBody s t
    pure (⟨k,v⟩,t)

def more (s : Site) : Nat → Tokens → Option (List Item × Tokens)
  | _,⟨.rc,_⟩::t => do
    let rest ← if s = .literal then take [.semi] t else some t
    pure ([],rest)
  | 0,_ => none
  | n+1,ts => do
    let (i,t) ← item s ts
    let t ← match s,t with
      | .literal,⟨.comma,_⟩::u => some u
      | .literal,⟨.rc,_⟩::_ => some t
      | .literal,_ => none
      | _,_ => some t
    let (is,t) ← more s n t
    pure (i::is,t)

end Read

end JsProof.Test262.ComputedOrder
