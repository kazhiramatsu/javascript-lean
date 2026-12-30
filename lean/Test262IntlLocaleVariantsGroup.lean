import Test262IntlLocaleVariantsGrid

/-!
Only an initialized local binding can be inspected. Guarded reads
must refer to the exact key tested by "in". Parsed option keys are
unique and all values on this path are string primitives.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleVariants
open Values Objects


open Intl.LocaleVariants
open Intl.Options (ascii)
open Intl.LocaleGetterOrder (Slot)
open JsProof.Test262.Runtime (Lexeme)
open IntlDateFraction (extra take Reader)

def property (name : String) : Option Slot :=
  Intl.LocaleGetterOrder.order.find? (fun k => decide (k.name = name))

def target : Reader Site
  | ⟨.word "toString",_⟩::⟨.lp,_⟩::⟨.rp,_⟩::ts => some (.showTag,ts)
  | ⟨.word "baseName",_⟩::ts => some (.baseName,ts)
  | ⟨.word name,_⟩::ts => do return (.get (← property name),ts)
  | _ => none

def expected : Reader Expected
  | ⟨.str s,_⟩::ts => some (.string s,ts)
  | ⟨.word "true",_⟩::ts => some (.boolean true,ts)
  | ⟨.word "false",_⟩::ts => some (.boolean false,ts)
  | ⟨.word "undefined",_⟩::ts => some (.missing,ts)
  | _ => none

def same (ts : Tokens) : Option (Check × Tokens) := do
  let ts ← take (compare ++ [.word "loc",.dot]) ts
  let (site,ts) ← target ts
  let ts ← take [.comma] ts
  let (answer,ts) ← expected ts
  let ts ← take [.rp,.semi] ts
  return (⟨site,answer,false⟩,ts)

def gated (ts : Tokens) : Option (Check × Tokens) := do
  let ⟨.str name,_⟩::ts ← take [.word "if",.lp] ts | none
  let ts ← take [.word "in",.word "loc",.rp,.lc] ts
  let (⟨.get key,answer,_⟩,ts) ← same ts | none
  guard (name = ascii key.name)
  let ts ← take [.rc] ts
  return (⟨.get key,answer,true⟩,ts)

def checks : Nat → Reader (List Check)
  | 0,_ => none
  | n+1,ts =>
    match same ts <|> gated ts with
    | none => some ([],ts)
    | some (c,rest) => do
      let (cs,ts) ← checks n rest
      return (c::cs,ts)

def options : Nat → List Slot → Reader Input
  | 0,_,_ => none
  | _+1,_,⟨.rc,_⟩::ts => some ([],ts)
  | n+1,seen,⟨.word name,_⟩::⟨.colon,_⟩::⟨.str s,_⟩::ts => do
    let key ← property name
    guard (!(seen.any fun k => decide (k = key)))
    match ts with
    | ⟨.rc,_⟩::rest => return ([(key,some s)],rest)
    | ⟨.comma,_⟩::rest =>
      let (xs,ts) ← options n (key::seen) rest
      return ((key,some s)::xs,ts)
    | _ => none
  | _+1,_,_ => none

def arguments (langtag : Option Text) (ts : Tokens) : Option (Text × Input × Tokens) := do
  let (s,ts) ← (match ts with
    | ⟨.str s,_⟩::ts => some (s,ts)
    | ⟨.word "langtag",_⟩::ts => langtag.map (fun s => (s,ts))
    | _ => none)
  match ts with
  | ⟨.comma,_⟩::⟨.lc,_⟩::rest =>
    let (b,rest) ← options (rest.length+1) [] rest
    return (s,b,rest)
  | _ => return (s,[],ts)

def group (langtag : Option Text) (first : Bool) (ts : Tokens) : Option (Group × Tokens) := do
  let ts ← take [.word "var"] ts <|> (if first then none else some ts)
  let ts ← take ([.word "loc",.eq] ++ create) ts
  let (s,b,ts) ← arguments langtag ts
  let ts ← take [.rp,.semi] ts
  let (cs,ts) ← checks (ts.length+1) ts
  guard (!cs.isEmpty)
  return (⟨s,b,cs⟩,ts)

end JsProof.Test262.IntlLocaleVariants
