import Test262HTMLDDADefaultsTerms

/-! The ordinary function and arrow both return the parameter to which
the default applies. Reading, counter use and return bindings are checked
in each scope before lowering the tiny call frame to binding operations. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDADefaults
open BoundInvocation (Input distinct)
open PrototypeGuards (consume)
open JsProof.Test262.Runtime (Tokens)

def parameters (count fn : String) (ts : Input) : Option Program := do
  let .word "const" :: .word first :: .eq :: .lp :: .word x :: t := ts | none
  let t ← consume [.eq,.word fn,.lp,.rp,.rp,.arrow,.word x,.semi,.word "const"] t
  let (subject,t) ← hostDecl t
  let n := Names.mk subject fn count
  guard (distinct (first::x::n.all))
  let t ← consume [.word first,.lp] (← assertion t)
  let (supplied,.rp::t) ← argument n t | none
  let (a,t) ← observedPair n (.parameter x none) supplied t
  let .word "function" :: .word second :: .lp :: .word left :: .comma :: .word y :: t := t | none
  guard (distinct (first::second::left::y::n.all))
  let t ← consume [.eq,.word fn,.lp,.rp,.rp,.lc,.word "return",.word y,.semi,.rc] t
  let .number k :: .comma :: t ← consume [.word second,.lp] (← assertion t) | none
  let (supplied,.rp::t) ← argument n t | none
  let (b,[]) ← observedPair n (.parameter y (some (left,k))) supplied t | none
  return ⟨.functions,n,[a,b]⟩

def lexical (ts : Input) : Option Program := do
  let ((count,fn),t) ← counterDecl true ts
  if let .word "const" :: .word x :: .eq :: .word "$262" :: rest := t then
    let (subject,rest) ← hostDecl (.word x :: .eq :: .word "$262" :: rest)
    return ← constant ⟨subject,fn,count⟩ rest
  parameters count fn t

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && PrototypeGuards.lines ts)
  let t := ts.map Runtime.Token.lexeme
  match t with
  | .word "var" :: _ => assignment t
  | .word "let" :: _ => lexical t
  | _ => none

theorem restricted {ts p} (ok : parse ts = some p) :
    lines ts = true ∧ PrototypeGuards.lines ts = true := by
  unfold parse at ok
  obtain ⟨_,valid,_⟩ := Objects.Assign.bind_some_iff.mp ok
  exact Bool.and_eq_true_iff.mp (GeneratorMeta.guarded valid)

end JsProof.Test262.HTMLDDADefaults
