import ObjectIntlOptionsProjectedFields
import Test262IntlChoiceRead
import Test262IntlSignSyntax

/-!
Read literal inputs and destructuring defaults in source order. A missing
element defaults to the value binding only for the corresponding binding
pattern. The first input can have a toString method in validOptions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlOptionsProjected
open Values Objects


open Intl.OptionsProjected
open Intl.Options.Choice (Input)
open Intl.Options (ascii)
open PromiseMethod (Reader take)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlSign.lexAll

inductive Claim where
  | field (present : Option Bool) (result : Option Text)
  | probe (expected : Text)
  | range
  deriving Repr, Lean.ToExpr, DecidableEq

structure Query where
  site : Site
  supplied : Input
  claim : Claim
  deriving Repr, Lean.ToExpr, DecidableEq

structure Program where
  helper : Bool
  calls : List Query
  deriving Repr, Lean.ToExpr, DecidableEq

namespace Read
abbrev Words := IntlSign.Read.Words
abbrev literal := IntlSign.Read.literal
abbrev text := IntlSign.Read.text
abbrev template := IntlSign.Read.template
abbrev rows {α : Type} := @IntlNumeral.Read.rows α

def create : Words := [.word "new",.word "Intl",.dot,.word "NumberFormat",.lp,
  .lb,.rb,.comma,.lc]
def resolved : Words := [.dot,.word "resolvedOptions",.lp,.rp,.semi]
def init : Words := [.word "const",.word "nf",.eq] ++ create
def finish : Words := [.rc,.rp,.semi,.word "const",.word "resolvedOptions",
  .eq,.word "nf"] ++ resolved
def same : Words := [.word "assert",.dot,.word "sameValue",.lp]

def has (key : String) (b : Bool) : Words :=
  same ++ [literal key,.word "in",.word "resolvedOptions",.comma,
    .word (if b then "true" else "false"),.rp,.semi]

def readback (key : String) (name : String) : Words :=
  same ++ [.word "resolvedOptions",.dot,.word key,.comma,.word name,.rp,.semi]

def guarded (k : String) (showField : Bool) : Words :=
  has k showField ++ readback k (if showField then "expected" else "undefined")

def term : Reader Input
  | ⟨.word "undefined",_⟩::t => some (.missing,t)
  | ⟨.str s,_⟩::t => some (.string s,t)
  | _ => none

def pair : Reader (Input × Text) := fun ts => do
  let (x,t) ← term (← take [.lb] ts)
  let (s,v) ← match t with
    | ⟨.comma,_⟩::u => text u
    | _ => do
      let .string actual := x | none
      pure (actual,t)
  return ((x,s),← take [.rb] v)

abbrev Pairs := List (Input × Text)

def make (s : Site) (pairs : Pairs) :=
  pairs.map fun (x,v) => Query.mk s x (.field (some true) (some v))

def binding : Words := [.word "for",.lp,.word "const",.lb,.word "value",.comma,
  .word "expected",.eq,.word "value",.rb,.word "of",.word "values",.rp,.lc]

def one (s : Site) (n : Nat) (options : Words) (xs : Pairs) (ts : Tokens) :
    Option Program := do
  guard (xs.length = n)
  let [] ← take (binding ++ init ++ options ++ finish ++ guarded s.field.key true ++ [.rc]) ts | none
  return ⟨false,make s xs⟩

def exposedUnit (u : String) := binding ++ init ++ [.word "style",.colon,literal "unit",.comma,
  .word "unitDisplay",.colon,.word "value",.comma,.word "unit",.colon,literal u,.comma] ++
  finish ++ guarded "unitDisplay" true ++ [.rc]

def unit (xs : Pairs) (ts : Tokens) : Option Program := do
  guard (xs.length = 4)
  let t ← take (exposedUnit "hour" ++ exposedUnit "percent" ++ [.word "for",.lp,.word "const",.lb,
    .word "value",.rb,.word "of",.word "values",.rp,.lc] ++ init ++ [.word "style",.colon,
    literal "percent",.comma,.word "unitDisplay",.colon,.word "value",.comma] ++ finish ++
    guarded "unitDisplay" false ++ [.rc,.word "const",.word "invalidValues",.eq,.lb]) ts
  let (ys,v) ← rows text 4 t
  guard (ys.length = 4)
  let ⟨.arrow,false⟩::w ← take [.semi,.word "for",.lp,.word "const",.word "unitDisplay",
    .word "of",.word "invalidValues",.rp,.lc,.word "assert",.dot,.word "throws",.lp,
    .word "RangeError",.comma,.lp,.rp] v | none
  let [] ← take (([.lc] : Words) ++ create ++ [.word "unitDisplay",.rc,.rp,.semi,.rc,.rp,.semi,.rc]) w | none
  return ⟨false,make (.unit .hour) xs ++ make (.unit .percentUnit) xs ++
    xs.map (fun (x,_) => ⟨.unit .percentStyle,x,.field (some false) none⟩) ++
    ys.map (fun y => ⟨.unit .decimal,.string y,.range⟩)⟩

def table (ts : Tokens) : Option Program := do
  let (xs,u) ← rows pair 5 (← take [.word "const",.word "values",.eq,.lb] ts)
  let t ← take [.semi] u
  one .notation 5 [.word "notation",.colon,.word "value",.comma] xs t <|>
    one .sign 5 [.word "signDisplay",.colon,.word "value",.comma] xs t <|>
    one (.compact .compact) 3 [.word "notation",.colon,literal "compact",.comma,
      .word "compactDisplay",.colon,.word "value"] xs t <|>
    unit xs t

end Read
end JsProof.Test262.IntlOptionsProjected
