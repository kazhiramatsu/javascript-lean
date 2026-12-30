import Test262RegExpRawUnitsProgram

/-! Whole statements only, with literal primitive arguments. The
checker recomputes the entered pattern independently of this grammar
filter so source identity is retained throughout the proof. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
namespace JsProof.Test262.RegExpRawUnits
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open StringFlags (Realm)
open RegExpSteps (ops)
open RegExpCore (AnswerId Code)
open RegExpSetSite (Literal Language Entered createRx entered)
open RegExpClassCapture (invoke Invoked invoked)
open RegExpGroupView (checkArray ComparedTo compared)
open RegExpMatch (Lookup)
open RegExpModifier (ctorName)
open RegExpLine (evalName)

abbrev lexAll := RegExpTemplateScan.lexAll

def origin : Reader Source
  | .word "eval"::.lp::.text s::.rp::ts => some (.evaluated s,ts)
  | .word "new"::.word "RegExp"::.lp::.text s::.comma::.text f::.rp::ts =>
      some (.construct s f,ts)
  | .word token::ts => some (.literal (Assignments.ascii token),ts)
  | _ => none

def receiver (src : Source) : Option Literal := match src with
  | .literal s | .evaluated s => delimit s
  | .construct p f => some ⟨p,f⟩

def admitted (src : Source) (arg : Text) : Bool := (receiver src).any fun x =>
  (compile x.pattern x.flags).any fun p => accepts p arg

def statement (method : String) (ts : Tokens) : Option (Row × Tokens) := do
  let (src, .dot::.word "exec"::.lp::.text input::.rp::.comma::rest) ← origin ts | none
  guard (admitted src input)
  match method,rest with
  | "compareArray",.lb::.text s::.rb::.rp::.semi::tail => some (⟨src,input,some s⟩,tail)
  | "sameValue",.word "null"::.rp::.semi::tail => some (⟨src,input,none⟩,tail)
  | _,_ => none

def rows : Nat → Tokens → Option Program
  | _,[] => some []
  | n+1,.word "assert"::.dot::.word method::.lp::ts => do
    let (q,t) ← statement method ts
    return q::(← rows n t)
  | _,_ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (!ts.isEmpty && RegExpArrowScan.permitted ts)
  rows 128 (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpRawUnits
