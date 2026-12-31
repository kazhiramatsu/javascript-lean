import Test262IntlLocaleVariantsGroup

/-!
A closed script containing a tag binding, a nonempty sequence of
locale constructions and any final RangeError assertions, or a table loop.
Every token must be consumed.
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

def bound : Tokens → Option Text × Tokens
  | ⟨.word "var",_⟩::⟨.word "langtag",_⟩::⟨.eq,_⟩::⟨.str s,_⟩::⟨.semi,_⟩::ts =>
    (some s,ts)
  | ts => (none,ts)

def throws : Nat → Tokens → Option (List Text)
  | _,[] => some []
  | 0,_::_ => none
  | n+1,ts => do
    let ⟨.str tag,_⟩::ts ← take ([.word "assert",.dot,.word "throws",.lp,
      .word "RangeError",.comma,.lp,.rp,.arrow] ++ create) ts | none
    let ts ← take [.rp,.rp,.semi] ts
    return tag::(← throws n ts)

def subsequent (langtag : Option Text) : Nat → Tokens → Option Program
  | 0,_ => none
  | n+1,ts =>
    match group langtag false ts with
    | some (g,rest) => do
      let p ← subsequent langtag n rest
      return {p with groups:=g::p.groups}
    | none => do return ⟨[],← throws (ts.length+1) ts⟩

def parse : Tokens → Option Program
  | ts@(⟨.word "const",_⟩::_) => readGrid ts
  | ts => do
    let (langtag,ts) := bound ts
    let (g,ts) ← group langtag true ts
    let p ← subsequent langtag (ts.length+1) ts
    return {p with groups:=g::p.groups}

end JsProof.Test262.IntlLocaleVariants
