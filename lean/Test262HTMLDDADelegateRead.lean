import Test262HTMLDDADelegateTerms

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDADelegate
open BoundInvocation (Input)
open PrototypeGuards (consume)
open JsProof.Test262.Runtime (Tokens)

def closeLoop (a source : String) (ts : Input) : Option Program := do
  let (ty,t) ← beginAssertion ts
  let .word item :: t ← consume [.word "function",.lp,.rp,.lc,.word "for",.lp,.word "var"] t
    | none
  guard (distinct [a,source,item])
  let t ← consume [.word "of",.word source,.rp,.word "break",.semi,.rc] t
  let [] ← PrototypeGlobals.finish t | none
  return ⟨.loop,ty,false⟩

def anonymous (a source : String) (count : Option String) (ts : Input) : Option Program := do
  let .word "var" :: .word g :: t := ts | none
  let t ← consume [.eq,.lp,.word "function",.star,.lp,.rp,.lc,.word "yield",.star,
    .word source,.semi,.rc,.rp,.lp,.rp] t
  let (ty,t) ← firstNext g t
  let .word arg :: .eq :: .str [] :: t ←
    consume [.word "function",.lp,.rp,.lc,.word "var"] t | none
  guard (distinct ([g,a,source,arg] ++ count.toList))
  let t ← consume [.semi,.word g,.dot,.word (if count.isSome then "throw" else "return"),
    .lp,.word arg,.rp,.semi,.rc] t
  let t ← PrototypeGlobals.finish t
  match count with
  | none =>
    let [] := t | none
    return ⟨.delegate .leave,ty,false⟩
  | some name => return ⟨.delegate .counter,ty,← observe name false t⟩

def viaAlias (ts : Input) : Option Program := do
  let .word "var" :: .word a :: t := ts | none
  let .word n :: .eq :: t ← consume [.eq,.word "$262",.dot,.word "IsHTMLDDA",.semi,.word "var"] t
    | none
  if let .number 0 :: .semi :: .word "var" :: .word src :: .eq :: rest := t then
    let .semi :: rest ← iterator .counter a n rest | none
    return ← anonymous a src (some n) rest
  let .semi :: t ← iterator .leave a "" t | none
  if let .word "var" :: _ := t then return ← anonymous a n none t
  closeLoop a n t

def named (ts : Input) : Option Program := do
  let .word "function" :: .star :: .word fn :: .lp :: .word param :: t := ts | none
  let .word count :: .eq :: .word "false" :: .semi :: .word "var" :: .word outer :: t ←
    consume [.rp,.lc,.word "yield",.star,.word param,.semi,.rc,.word "var"] t | none
  guard (distinct [fn,param,count,outer])
  let .rp :: t ← iterator .flag "" count (← consume [.eq,.word fn,.lp] t) | none
  let (ty,t) ← firstNext outer t
  let t ← consume [.lp,.rp,.arrow,.word outer,.dot,.word "throw",.lp,.str [],.rp] t
  return ⟨.delegate .flag,ty,← observe count true (← PrototypeGlobals.finish t)⟩

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && PrototypeGuards.lines ts)
  let input := ts.map Runtime.Token.lexeme
  match input with
  | .word "var" :: _ => viaAlias input
  | _ => named input

theorem restricted {ts p} (ok : parse ts = some p) :
    lines ts = true ∧ PrototypeGuards.lines ts = true := by
  unfold parse at ok
  obtain ⟨_,yes,_⟩ := Objects.Assign.bind_some_iff.mp ok
  exact Bool.and_eq_true_iff.mp (GeneratorMeta.guarded yes)

end JsProof.Test262.HTMLDDADelegate
