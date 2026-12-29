import Test262DescriptorBagArgumentsRun

/-! The anonymous function is called exactly once. The outer object
binding cannot be shadowed, and the only uses of arguments write one
descriptor field and pass the object as the item's descriptor. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorBagArguments
open DescriptorScripts (Statement Scalar localName)
open DescriptorScripts.Parser (Tokens Reader formals actualList statement expr)
open Assignments (ascii)

abbrev lexAll := SearchScripts.lexAll

def binding (x : String) := localName x && x != "arguments" && x != "eval"

def rhs : DescriptorScripts.Expr → Bool
  | .scalar _ | .closure (.constant _) | .closure .empty => true
  | _ => false

def writes (s : Statement) : Bool :=
  match s with
  | .act (.write (.name "arguments") (.scalar (.constant (.text key))) v) =>
    ["writable","value","enumerable","configurable","get","set"].any (fun x => ascii x == key) &&
      rhs v
  | _ => false

def field (target : String) : Statement → Option Values.Text
  | .act (.evaluate (.apply .defineMany (.name x)
      (.field .literal key (.name "arguments")) _)) => do
    guard (x == target && DescriptorScripts.ordinaryName key)
    return key
  | _ => none

def expectation : DescriptorScripts.Expr → Bool
  | .literal => true
  | .field prev _ (.scalar _) => expectation prev
  | _ => false

def verify (x : String) (key : Values.Text) : Statement → Bool
  | .verify (.name y) (.scalar (.constant (.text label))) expect _ =>
    x == y && key == label && expectation expect
  | _ => false

def condition (x : String) (key : Values.Text) : DescriptorScripts.Expr → Bool
  | .equal false (.member (.name y) (.scalar (.constant (.text label)))) (.scalar _) =>
    x == y && key == label
  | _ => false

def final (x fn : String) (key : Values.Text) : Tokens → Option (Statement × List Scalar)
  | .word "return" :: ts => do
    let (test,.semi :: .rc :: .semi :: .word "assert" :: .lp :: .word called :: .lp :: xs) ←
      expr ts | none
    guard (condition x key test && called == fn)
    let (args,endArgs) ← actualList xs.length xs
    match endArgs with
    | [.rp,.semi] | [.comma,.text _,.rp,.semi] => return (.check test,args)
    | _ => none
  | ts => do
    let (test,.rc :: .semi :: .word called :: .lp :: xs) ← statement ts | none
    guard (verify x key test && called == fn)
    let (args,[.semi]) ← actualList xs.length xs | none
    return (test,args)

def read (xs : Tokens) : Option Call := do
  let .word "var" :: .word x :: .gt :: .lc :: .rc :: .semi :: .word "var" :: .word fn ::
    .gt :: .word "function" :: .lp :: ts := xs | none
  guard (binding x && binding fn && x != fn)
  let (params,.lc :: ts) ← formals ts.length ts | none
  guard (params.all binding && !params.contains x && !params.contains fn)
  let (assign,ts) ← statement ts
  guard (writes assign)
  let (define,ts) ← statement ts
  let k ← field x define
  let (test,args) ← final x fn k ts
  return ⟨x,⟨params,args,[assign,define,test]⟩⟩

def parse (ts : Lex.Tokens) : Option Program := do
  guard (DescriptorScripts.contiguous ts)
  return [← read (ts.map Lex.Token.kind)]

end JsProof.Test262.DescriptorBagArguments
