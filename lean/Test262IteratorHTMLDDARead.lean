import Test262IteratorHTMLDDAScript

/-! The single arrow is fixed by its declaration and the identity
body. All bindings are distinct, never reassigned and in scope before
use. Assertions may read the same binding as the input. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorHTMLDDA
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input Reader)
open PrototypeGuards (consume lines)

def identityArrow : Reader String
  | .word "const" :: .word f :: .eq :: .lp :: .word x :: .rp :: .arrow ::
      .word y :: .semi :: t => do
    guard (IteratorHTMLDDA.identifier f && IteratorHTMLDDA.identifier x && x == y)
    return (f,t)
  | _ => none

def query : String → Option Query
  | "every" => some .every
  | "some" => some .someTrue
  | "find" => some .find
  | _ => none

def command (f : String) (bound : List String) : Reader Command
  | .word kw :: .word name :: .eq :: t => do
    guard ((kw == "const" || kw == "let") && IteratorHTMLDDA.identifier name && name != f && !bound.contains name)
    let (x,.semi :: t) ← atom bound t | none
    return (.bindName name x,t)
  | ts => do
    let .lb :: t ← IteratorEager.assertion ts | none
    let (x,t) ← atom bound t
    let .word m :: t ← consume [.rb,.dot,.word "values",.lp,.rp,.dot] t | none
    let q ← query m
    let t ← consume [.lp,.word f,.rp,.comma] t
    let (wanted,t) ← atom bound t
    return (.compare q x wanted,← PrototypeGlobals.finish t)

def commands (f : String) : Nat → List String → Input → Option (List Command)
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,bound,t => do
    let (c,t) ← command f bound t
    let names := match c with
      | .bindName x _ => x :: bound
      | _ => bound
    return c :: (← commands f n names t)

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && IteratorInputs.arrows ts)
  let (f,t) ← identityArrow (ts.map Runtime.Token.lexeme)
  let cs ← commands f 24 [] t
  guard (cs.any fun c => match c with | .compare .. => true | _ => false)
  return ⟨cs⟩

theorem restricted {ts p} (ok : parse ts = some p) :
    lines ts = true ∧ IteratorInputs.arrows ts = true := by
  unfold parse at ok
  obtain ⟨_,valid,_⟩ := Objects.Assign.bind_some_iff.mp ok
  exact Bool.and_eq_true_iff.mp (GeneratorMeta.guarded valid)

end JsProof.Test262.IteratorHTMLDDA
