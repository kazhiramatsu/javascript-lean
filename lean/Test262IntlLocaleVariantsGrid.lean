import Test262IntlLocaleVariantsCheck
import Test262IntlDateFractionSyntax
import Test262IntlLocaleCut

/-!
Read variant rows with explicit undefined. The four-step loop is
accepted only with the exact fallbacks, parenthesization and unobservable
diagnostic templates. Each assertion compares a rendered result to its
own independently read output.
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

abbrev Tokens := Runtime.Tokens
abbrev Words := List Lexeme

def showOptions := "`{variants: ${typeof variants === \"string\" ? `\"${variants}\"` : variants}}`"
def message (tail : String) :=
  "`new Intl.Locale(\"${lang}" ++ tail ++ "\", ${optionsRepr}).toString() returns \"${expect}\"`"

def next : IntlLocaleCut.Step := fun line c cs =>
  match c,cs with
  | '`', _ =>
    let raw := c::cs
    extra showOptions raw <|> extra (message "") raw <|>
      extra (message "-fonipa") raw <|> extra (message "-u-ca-gregory") raw <|>
      extra (message "-fonipa-u-ca-gregory") raw
  | '|','|'::'='::_ => none
  | '|','|'::rest => some (.symbol (.word "||"),rest)
  | '=','>'::_ => if line then none else Runtime.Lex.read false line c cs
  | _,_ => Runtime.Lex.read false line c cs

def lexAll := IntlLocaleCut.lexAll next

structure Row where
  lang : Text
  variants : Option Text
  baseName : Option Text
  deriving Lean.ToExpr, Repr

def maybeString : Reader (Option Text)
  | ⟨.str s,_⟩::rest => some (some s,rest)
  | ⟨.word "undefined",_⟩::rest => some (none,rest)
  | _ => none

def row : Reader Row
  | ⟨.lb,_⟩::⟨.str lang,_⟩::⟨.comma,_⟩::ts => do
    let (v,ts) ← maybeString ts
    let ts ← take [.comma] ts
    let (b,ts) ← maybeString ts
    let ts ← take [.rb,.comma] ts
    return (⟨lang,v,b⟩,ts)
  | _ => none

def rows : Nat → Reader (List Row)
  | 0,_ => none
  | _+1,⟨.rb,_⟩::⟨.semi,_⟩::ts => some ([],ts)
  | n+1,ts => do
    let (a,ts) ← row ts
    let (rest,ts) ← rows n ts
    return (a::rest,ts)

def fallback (r : Row) (lang : Text) :=
  match r.baseName with
  | some answer => if answer.isEmpty then lang else answer
  | none => lang

def render (r : Row) (suffix calendar : String) : Group :=
  let base := r.lang ++ ascii suffix
  ⟨base ++ ascii calendar,[(.field .variants,r.variants)],
    [⟨.showTag,.string (fallback r base ++ ascii calendar),false⟩]⟩

def grid (r : Row) : List Group :=
  [render r "" "",render r "-fonipa" "",render r "" "-u-ca-gregory",
   render r "-fonipa" "-u-ca-gregory"]

def create : Words := [.word "new",.word "Intl",.dot,.word "Locale",.lp]
def compare : Words := [.word "assert",.dot,.word "sameValue",.lp]

def lap (tail : String) (answer : Words) : Words :=
  [.word "instance",.eq] ++ create ++ [.word "lang"] ++
  (if tail = "" then [] else [.plus,.str (ascii tail)]) ++
  [.comma,.word "options",.rp,.semi,.word "expect",.eq] ++ answer ++ [.semi] ++ compare ++
  [.word "instance",.dot,.word "toString",.lp,.rp,.comma,.word "expect",.comma,
   .word (message tail),.rp,.semi]

def loop : Words :=
  let plain : Words := [.word "baseName",.word "||",.word "lang"]
  let phon : Words := [.word "baseName",.word "||",.lp,.word "lang",.plus,
    .str (ascii "-fonipa"),.rp]
  let extra : Words := [.rp,.plus,.str (ascii "-u-ca-gregory")]
  [.word "for",.lp,.word "const",.lb,.word "lang",.comma,.word "variants",.comma,
   .word "baseName",.rb,.word "of",.word "validVariantsOptions",.rp,.lc,
   .word "let",.word "options",.eq,.lc,.word "variants",.rc,.semi,
   .word "let",.word "optionsRepr",.eq,.word showOptions,.semi,
   .word "let",.word "instance",.semi,.word "let",.word "expect",.semi] ++
  lap "" plain ++ lap "-fonipa" phon ++ lap "-u-ca-gregory" (.lp::plain ++ extra) ++
  lap "-fonipa-u-ca-gregory" (.lp::phon ++ extra) ++ [.rc]

def readGrid (ts : Tokens) : Option Program := do
  let ts ← take [.word "const",.word "validVariantsOptions",.eq,.lb] ts
  let (items,ts) ← rows (ts.length+1) ts
  let [] ← take loop ts | none
  return {groups:=items.flatMap grid}

end JsProof.Test262.IntlLocaleVariants
