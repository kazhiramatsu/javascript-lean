import Test262DecoratorGroupsSyntax

/-!
Consume all tokens. Distinguish outer var initializers and declarations, private references within a static block and the restricted no-line-terminator positions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DecoratorGroups
open JsProof.Test262.Runtime (Tokens Token Lexeme)

namespace Decode
abbrev Input (A : Type) := Tokens → Option (A × Tokens)

def many (one : Input A) : Nat → Input (List A)
  | 0,_ => none
  | n+1,ts =>
    match one ts with
    | none => some ([],ts)
    | some (x,more) => do
      let (xs,rest) ← many one n more
      some (x::xs,rest)

def someList (one : Input A) (ts : Tokens) : Option (List A × Tokens) := do
  let (x,more) ← one ts
  let (xs,rest) ← many one (ts.length+1) more
  some (x::xs,rest)

def unique : List Label → Bool
  | [] => true
  | n::ns => !ns.any (fun k => decide (k = n)) && unique ns

def names (one : Input Label) (ts : Tokens) : Option (List Label × Tokens) := do
  let (ns,t) ← someList one ts
  guard (unique ns)
  some (ns,t)

def alias : Input Label
  | ⟨.word "var",_⟩ :: ⟨.word n,_⟩ :: ⟨.eq,_⟩ :: ⟨.word "decorator",_⟩ :: ⟨.semi,_⟩ :: t => do
    some (← Label.read n,t)
  | _ => none

def hoisted : Input Label
  | ⟨.word "function",_⟩ :: ⟨.word n,_⟩ :: ⟨.lp,_⟩ :: ⟨.rp,_⟩ ::
      ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: t => do some (← Label.read n,t)
  | _ => none

def concise : Input Label
  | ⟨.word n,_⟩ :: ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: ⟨.comma,_⟩ :: t => do
    some (← Label.read n,t)
  | _ => none

def hiddenMethod : Input Label
  | ⟨.word "static",_⟩ :: ⟨.word n,_⟩ :: ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: t => do
    some (← Label.readPrivate n,t)
  | _ => none

def autoField : Input Label
  | ⟨.word "accessor",_⟩ :: ⟨.word n,false⟩ :: ⟨.semi,_⟩ :: t => do
    some (← Label.read n,t)
  | _ => none

def terminator : Tokens → Option Tokens
  | ⟨.semi,_⟩ :: t => some t
  | ⟨k,true⟩ :: t => some (⟨k,true⟩ :: t)
  | _ => none

def setup : Input Prelude
  | ⟨.word "function",_⟩ :: ⟨.word "decorator",_⟩ :: ⟨.lp,_⟩ :: ⟨.rp,_⟩ ::
      ⟨.lc,_⟩ :: ⟨.word "return",_⟩ :: ⟨.lp,false⟩ :: ⟨.rp,_⟩ :: ⟨.arrow,false⟩ ::
      ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: ⟨.semi,_⟩ :: ⟨.rc,_⟩ :: t => do
    let (ns,rest) ← names alias t
    some (⟨.aliases,ns⟩,rest)
  | ⟨.word "let",_⟩ :: ⟨.word "ns",_⟩ :: ⟨.eq,_⟩ :: ⟨.lc,_⟩ :: t => do
    let (ns,⟨.rc,_⟩ :: tail) ← names concise t | none
    some (⟨.methods,ns⟩,← terminator tail)
  | ts => do
    let (ns,rest) ← names hoisted ts
    some (⟨.functions,ns⟩,rest)

def expression : Input Expr
  | ⟨.lp,_⟩ :: ⟨.word n,_⟩ :: ⟨.rp,_⟩ :: t => do some (⟨.parens,← Label.read n⟩,t)
  | ⟨.word "ns",_⟩ :: ⟨.dot,_⟩ :: ⟨.word n,_⟩ :: t => do some (⟨.property,← Label.read n⟩,t)
  | ⟨.word "C",_⟩ :: ⟨.dot,_⟩ :: ⟨.word n,_⟩ :: t => do
    some (⟨.privateRef,← Label.readPrivate n⟩,t)
  | ⟨.word n,_⟩ :: ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: t => do some (⟨.call,← Label.read n⟩,t)
  | ⟨.word n,_⟩ :: t => do some (⟨.identifier,← Label.read n⟩,t)
  | _ => none

def marker : Input Expr
  | ⟨.word "@",_⟩ :: ts => expression ts
  | _ => none

def decorators := someList marker

def elements (p : Prelude) (ts : Tokens) : Option Program := do
  let (a,⟨.word "method",_⟩ :: ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: t) ←
    decorators ts | none
  let (b,⟨.word "static",_⟩ :: ⟨.word "method",_⟩ :: ⟨.lp,_⟩ :: ⟨.rp,_⟩ ::
      ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: u) ← decorators t | none
  let (c,⟨.word "field",_⟩ :: ⟨.semi,_⟩ :: v) ← decorators u | none
  let (d,[⟨.word "static",_⟩,⟨.word "field",_⟩,⟨.semi,_⟩,⟨.rc,_⟩]) ← decorators v | none
  some (.elements p a b c d)

def outer (p : Prelude) : Tokens → Option Program
  | ⟨.word "class",_⟩ :: ⟨.word "C",_⟩ :: ⟨.lc,_⟩ :: ts => elements p ts
  | ⟨.word "var",_⟩ :: ⟨.word "C",_⟩ :: ⟨.eq,_⟩ :: ts => do
    let (ds,[⟨.word "class",_⟩,⟨.lc,_⟩,⟨.rc,_⟩,⟨.semi,_⟩]) ← decorators ts | none
    some (.top p true ds)
  | ts => do
    let (ds,[⟨.word "class",_⟩,⟨.word "C",_⟩,⟨.lc,_⟩,⟨.rc,_⟩]) ← decorators ts | none
    some (.top p false ds)

def block (ns : List Label) : Tokens → Option Program
  | ⟨.word "var",_⟩ :: ⟨.word "D",_⟩ :: ⟨.eq,_⟩ :: ts => do
    let (ds,[⟨.word "class",_⟩,⟨.lc,_⟩,⟨.rc,_⟩,⟨.rc,_⟩,⟨.rc,_⟩,⟨.semi,_⟩]) ←
      decorators ts | none
    some (.inner ns true ds)
  | ts => do
    let (ds,[⟨.word "class",_⟩,⟨.word "D",_⟩,⟨.lc,_⟩,⟨.rc,_⟩,⟨.rc,_⟩,⟨.rc,_⟩]) ←
      decorators ts | none
    some (.inner ns false ds)

def accessors (expr : Bool) (ts : Tokens) : Option Program := do
  let (ns,⟨.rc,_⟩ :: rest) ← names autoField ts | none
  match expr,rest with
  | false,[] | true,[⟨.semi,_⟩] => some (.accessors expr ns)
  | _,_ => none

end Decode

def parse : Tokens → Option Program
  | ⟨.word "class",_⟩ :: ⟨.word "C",_⟩ :: ⟨.lc,_⟩ ::
      ⟨.word "accessor",b⟩ :: ts => Decode.accessors false (⟨.word "accessor",b⟩ :: ts)
  | ⟨.word "class",_⟩ :: ⟨.word "C",_⟩ :: ⟨.lc,_⟩ :: ts => do
    let (ns,⟨.word "static",_⟩ :: ⟨.lc,_⟩ :: t) ← Decode.names Decode.hiddenMethod ts | none
    Decode.block ns t
  | ⟨.word "var",_⟩ :: ⟨.word "C",_⟩ :: ⟨.eq,_⟩ :: ⟨.word "class",_⟩ :: ⟨.lc,_⟩ :: ts =>
    Decode.accessors true ts
  | ts => do
    let (p,rest) ← Decode.setup ts
    Decode.outer p rest

end JsProof.Test262.DecoratorGroups
