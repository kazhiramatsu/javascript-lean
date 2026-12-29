import Test262AccessorCatalogueProbe
import Test262FunctionAliasChunk

/-!
Each block ends at a semicolon. There are no declarations, inner directives, assignments or free variables in the accepted syntax. The dotted and bracketed forms reduce to one property key. Every diagnostic consumes a literal message and an optional independent typeof operand.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AccessorCatalogue
open Values (Text Number)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor Key Heap)
open IntrinsicType (Path Callability typeOf)

open ProtoRealm.Read (take)
abbrev Tokens := Runtime.Tokens
abbrev lex := FunctionAlias.lex

namespace Read

def nameOK (s : String) := match bytes s with
  | c::cs => idStart c && cs.all idPart
  | _ => false

def field : Tokens → Option (String × Tokens)
  | ⟨.dot,_⟩::⟨.word k,_⟩::ts => do
    guard (nameOK k)
    pure (k,ts)
  | ⟨.lb,_⟩::⟨.str t,_⟩::⟨.rb,_⟩::ts => do
    let k := String.ofList (t.map Char.ofNat)
    guard (nameOK k && ascii k = t)
    pure (k,ts)
  | _ => none

def path : Tokens → Option (Path × Tokens)
  | ⟨.word "this",_⟩::ts => do
    let (k,t) ← field ts
    pure (.global k,t)
  | ⟨.word root,_⟩::ts => do
    guard (families.any (fun f => f.name = root))
    let (k,t) ← field ts
    match t with
    | ⟨.dot,_⟩::_ | ⟨.lb,_⟩::_ =>
      guard (k = "prototype")
      let (m,t) ← field t
      pure (.member root m,t)
    | _ => pure (.field root k,t)
  | _ => none

def operand : Tokens → Option (Path × Tokens)
  | ⟨.lp,_⟩::ts => do
    let (p,t) ← path ts
    pure (p,← take [.rp] t)
  | ts => path ts

def compare : Tokens → Option (Bool × Text × Tokens)
  | ⟨.word "!==",_⟩::⟨.str ty,_⟩::ts => some (true,ty,ts)
  | ⟨.same,_⟩::⟨.str ty,_⟩::ts => some (false,ty,ts)
  | _ => none

def diagnostic : Tokens → Option (Option Path × Tokens)
  | ⟨.plus,_⟩::⟨.lp,_⟩::⟨.word "typeof",_⟩::ts => do
    let (p,t) ← operand ts
    pure (some p,← take [.rp] t)
  | ts => some (none,ts)

def statement (ts : Tokens) : Option (Question × Tokens) := do
  let t ← take [.word "if",.lp,.word "typeof"] ts
  let (candidate,t) ← operand t
  let (ne,ty,t) ← compare t
  let ⟨.word "new",false⟩::t ← take [.rp,.word "throw"] t | none
  let ⟨.str _,_⟩::t ← take [.word "Test262Error",.lp] t | none
  let (detail,t) ← diagnostic t
  pure (⟨candidate,ne,ty,detail⟩,← take [.rp,.semi] t)

def block : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (q,t) ← statement ts
    pure (q :: (← block n t))

end Read

def parse := Read.block 96

end JsProof.Test262.AccessorCatalogue
