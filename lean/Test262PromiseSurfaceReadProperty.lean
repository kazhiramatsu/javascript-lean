import Test262PromiseSurfaceReadCore

/-!
Recognize the exact propertyHelper operations used in this profile, with explicit descriptor attributes and no restore option. A reader for multiple statements consumes its entire tail.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseSurface.Read
open JsProof.Test262.Runtime (Lexeme)
open GeneratorMeta (ascii key)
open PromiseMethod (take)

def spec (ts : Tokens) : Option (Spec × Tokens) := do
  let (d,t) ← ProxyOrigin.Read.descriptor ts
  let some w := d.writable | none
  let some e := d.enumerable | none
  let some c := d.configurable | none
  let v ← match d.value with
    | none => some none
    | some (.primitive v) => some (some v)
    | _ => none
  return (⟨v,w,e,c⟩,t)

-- ASI only before the next verifyProperty statement or EOF.
def terminator : Tokens → Option Tokens
  | [] => some []
  | ⟨.semi,_⟩ :: ts => some ts
  | ⟨.word "verifyProperty",true⟩ :: more => some (⟨.word "verifyProperty",true⟩ :: more)
  | _ => none

def readSpec (head : List Lexeme) (ts : Tokens) : Option (Spec × Tokens) := do
  let t ← take [.word "verifyProperty",.lp] ts
  let (d,t) ← spec (← take [.comma] (← take head t))
  return (d,← terminator (← take [.rp] t))

def record (ts : Tokens) : Option (List Probe) := do
  let (p,t) ← readSpec [.word "instance",.comma,.str (ascii "promise")] ts
  let (r,t) ← readSpec [.word "instance",.comma,.str (ascii "resolve")] t
  let (q,[]) ← readSpec [.word "instance",.comma,.str (ascii "reject")] t | none
  return [.data .record (key "promise") p,.data .record (fieldName false) r,
    .data .record (fieldName true) q]

def species (ts : Tokens) : Option (List Probe) := do
  let writing := take [.word "verifyNotWritable",.lp,.word "Promise",.comma,
    .word "Symbol",.dot,.word "species",.comma,.word "Symbol",.dot,.word "species",.rp,.semi] ts
  let t ← take [.word "verifyNotEnumerable",.lp,.word "Promise",.comma,.word "Symbol",
    .dot,.word "species",.rp,.semi] (writing.getD ts)
  let [] ← take [.word "verifyConfigurable",.lp,.word "Promise",.comma,.word "Symbol",
    .dot,.word "species",.rp,.semi] t | none
  return [.accessor writing.isSome]

def prototype (ts : Tokens) : Option (List Probe) := do
  let t ← take [.word "verifyProperty",.lp,.word "Promise",.dot,.word "prototype",.comma] ts
  let (k,t) ← match t with
    | ⟨.str s,_⟩ :: rest => do
      guard ([Method.recover,.cleanup,.chain].any (fun m => ascii m.name == s))
      pure (Objects.Key.string s,rest)
    | _ => do
      pure (GeneratorMeta.tag,← take [.word "Symbol",.dot,.word "toStringTag"] t)
  let (d,t) ← spec (← take [.comma] t)
  let [] ← terminator (← take [.rp] t) | none
  return [.data .proto k d]

def probes (scope : Scope) (ts : Tokens) : Option (List Probe) := do
  if ts.isEmpty then return []
  match scope with
  | .record => record ts
  | .global => prototype ts <|> species ts
  | .descriptor x =>
    if let some (d,[]) := readSpec [.word x,.dot,.word "get",.comma,.str (ascii "length")] ts then
      return [.data .getter (key "length") d]
    species ts
  | .instance => none

end JsProof.Test262.PromiseSurface.Read
