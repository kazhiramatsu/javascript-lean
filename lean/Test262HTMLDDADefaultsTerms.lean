import Test262HTMLDDADefaultsRun
import Test262PrototypeGuardsTerms
import Test262PrototypeGlobalsTerms

/-! Top-level var, let and const sites and the captured counter.
The count binding, function, imported host identity and destinations
must be separate identifiers. Only the named default can mutate the count. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDADefaults
open BoundInvocation (Input Reader distinct)
open PrototypeGuards (consume)
open JsProof.Test262.Runtime (Tokens)

abbrev lexAll := BoundInvocation.lexAll

def lines : Tokens → Bool
  | ⟨.arrow,true⟩ :: _ => false
  | _::ts => lines ts
  | [] => true

def counterDecl (lexical : Bool) (ts : Input) : Option ((String × String) × Input) := do
  let k := if lexical then "let" else "var"
  let f := if lexical then "const" else "var"
  let .word c :: t ← consume [.word k] ts | none
  let .word fn :: t ← consume [.eq,.number 0,.semi,.word f] t | none
  let t ← consume [.eq,.word "function",.lp,.rp,.lc,.word c,.addEq,.number 1,.semi,.rc,.semi] t
  return ((c,fn),t)

def hostDecl : Reader String
  | .word x :: .eq :: .word "$262" :: .dot :: .word "IsHTMLDDA" :: .semi :: t => some (x,t)
  | _ => none

def argument (n : Names) : Reader Bool
  | .word x :: t => do
    if x == n.subject then return (true,t)
    guard (x == "undefined")
    return (false,t)
  | _ => none

def assertion := consume [.word "assert",.dot,.word "sameValue",.lp]

def observedPair (n : Names) (site : Site) (supplied : Bool) (ts : Input) :
    Option (Trial × Input) := do
  let .comma :: t := ts | none
  let (expected,t) ← argument n t
  let t ← assertion (← PrototypeGlobals.finish t)
  let .word c :: .comma :: .number k :: rest := t | none
  guard (c == n.count)
  return (⟨site,supplied,expected,k⟩,← PrototypeGlobals.finish rest)

def reference (x : String) : Option String → Input
  | none => [.word x]
  | some k => [.word x,.dot,.word k]

def destructure (n : Names) (x : String) (field : Option String) (array lexical : Bool)
    (ts : Input) : Option (Trial × Input) := do
  guard (distinct (x :: n.all))
  let place := reference x field
  let start := if lexical then Runtime.Lexeme.word "const" else .lp
  let opening := if array then Runtime.Lexeme.lb else .lc
  let closing := if array then Runtime.Lexeme.rb else .rc
  let t ← consume [start,opening] ts
  let t ← consume place t
  let t ← consume [.eq,.word n.counter,.lp,.rp,closing,.eq,opening] t
  let t ← if array then some t else consume [.word x,.colon] t
  let (supplied,t) ← argument n t
  let t ← consume (if lexical then [closing,.semi] else [closing,.rp,.semi]) t
  let t ← consume place (← assertion t)
  let site := if lexical then Site.lexical x array else Site.assign x field array
  observedPair n site supplied t

def assignment : Input → Option Program
  | .word "var" :: .word x :: .eq :: .word "$262" :: t => do
    let (subject,t) ← hostDecl (.word x :: .eq :: .word "$262" :: t)
    let ((count,fn),.word "var" :: .word a :: .semi :: t) ← counterDecl false t | none
    let n := Names.mk subject fn count
    let (first,.word "var" :: .word base :: .eq :: .lc :: .rc :: .semi :: t) ←
      destructure n a none true false t | none
    let .lp :: .lb :: .word _ :: .dot :: .word k :: _ := t | none
    guard (a != base && Destructuring.Read.fieldName k && JsProof.identifier k)
    let (second,[]) ← destructure n base (some k) true false t | none
    return ⟨.varArray,n,[first,second]⟩
  | t => do
    let ((count,fn),.word "var" :: .word a :: .comma :: t) ← counterDecl false t | none
    let (subject,t) ← hostDecl t
    let n := Names.mk subject fn count
    let (first,[]) ← destructure n a none false false t | none
    return ⟨.varObject,n,[first]⟩

def constant (n : Names) (ts : Input) : Option Program := do
  let .word "const" :: k :: .word x :: _ := ts | none
  guard (k = .lb ∨ k = .lc)
  let (t,[]) ← destructure n x none (decide (k = .lb)) true ts | none
  return ⟨.lexical,n,[t]⟩

end JsProof.Test262.HTMLDDADefaults
