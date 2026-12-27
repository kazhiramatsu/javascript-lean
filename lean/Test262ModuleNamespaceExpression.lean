import Test262ModuleNamespaceTerms

/-!
Namespace operations, comparisons and assertion wrappers. Keep strict writes separate from Reflect calls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleNamespace
open Values

open JsProof.Test262.Runtime hiding Datum
open ModuleLive
namespace Parse
open ModuleLive.Parse (Reader binding literal terminate closeAssertion)

def keyed (ts : Tokens) : Option (String × KeyExpr × Tokens) := do
  let (x,rest) ← binding ts
  let (k,tail) ← field rest
  return (x,k,tail)

def membership (ts : Tokens) : Option (Term × Tokens) := do
  let (k,⟨.word "in",_⟩ :: rest) ← key ts | none
  let (p,tail) ← path rest
  return (.apply .has p k,tail)

def relation (x : String) : Reader Term
  | ⟨.word "instanceof",_⟩ :: ⟨.word "Object",_⟩ :: tail =>
    some (.proto .instance ⟨x,none⟩,tail)
  | ⟨.dot,_⟩ :: ⟨.word "length",_⟩ :: ⟨op,_⟩ :: ⟨.number n,_⟩ :: tail => do
    guard (n ≤ 9007199254740991 && (op == .both || op == .arrow))
    return (.lengthTest x (op == .arrow) n,tail)
  | ⟨.dot,_⟩ :: ⟨.word "indexOf",_⟩ :: ⟨.lp,_⟩ ::
      ⟨.word "Symbol",_⟩ :: ⟨.dot,_⟩ :: ⟨.word "toStringTag",_⟩ :: ⟨.rp,_⟩ ::
      ⟨.both,_⟩ :: more => do
    match more with
    | ⟨.minus,_⟩ :: ⟨.number 1,_⟩ :: tail => return (.tagTest x 0,tail)
    | ⟨.number n,_⟩ :: tail =>
      guard (n ≤ 9007199254740991)
      return (.tagTest x (n+1),tail)
    | _ => none
  | _ => none

def basic : Reader Term
  | ⟨.bang,_⟩ :: ⟨.word "Object",_⟩ :: ⟨.dot,_⟩ :: ⟨.word "isFrozen",_⟩ :: ⟨.lp,_⟩ :: ts => do
    let (p,⟨.rp,_⟩ :: tail) ← path ts | none
    return (.frozen p true,tail)
  | ⟨.word "typeof",_⟩ :: ⟨.word "Object",_⟩ :: ⟨.dot,_⟩ ::
    ⟨.word "setPrototypeOf",_⟩ :: tail => some (.typeOfSetPrototype,tail)
  | ⟨.word "typeof",_⟩ :: ts => do
    let (x,k,tail) ← keyed ts
    return (.typeOfMember x k,tail)
  | ⟨.word "delete",_⟩ :: ts => do
    let (x,k,tail) ← keyed ts
    return (.apply (.delete true) ⟨x,none⟩ k,tail)
  | ⟨.word "Object",_⟩ :: ⟨.dot,_⟩ :: ⟨.word "prototype",_⟩ :: ⟨.dot,_⟩ ::
      ⟨.word f,_⟩ :: ⟨.dot,_⟩ :: ⟨.word "call",_⟩ :: ⟨.lp,_⟩ :: ts => do
    if f == "hasOwnProperty" then args .own ts
    else if f == "propertyIsEnumerable" then args .enumerable ts
    else none
  | ⟨.word "Object",_⟩ :: ⟨.dot,_⟩ :: ⟨.word f,_⟩ :: ⟨.lp,_⟩ :: ts => call false f ts
  | ⟨.word "Reflect",_⟩ :: ⟨.dot,_⟩ :: ⟨.word f,_⟩ :: ⟨.lp,_⟩ :: ts => call true f ts
  | ⟨.word "Symbol",_⟩ :: ts => do
    let (_,rest) ← freshSymbol ts
    return (.symbol,rest)
  | ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: tail => some (.object,tail)
  | ts => do
    if let some (d,rest) := literal ts then return (.literal d,rest)
    let (x,rest) ← binding ts
    if let some result := relation x rest then return result
    if let some (k,more) := field rest then return (.get x k,more)
    return (.localName x,rest)

def term (ts : Tokens) : Option (Term × Tokens) :=
  membership ts <|> basic ts

def assignment (ts : Tokens) : Option (Term × Tokens) := do
  let (x,k,⟨.eq,_⟩ :: rest) ← keyed ts | none
  let (d,tail) ← literal rest
  return (.apply (.set true d) ⟨x,none⟩ k,tail)

def loop : Reader Term
  | ⟨.word "for",_⟩ :: ⟨.lp,_⟩ :: ⟨.word "var",_⟩ :: ts => do
    let (x,⟨.word "in",_⟩ :: rest) ← binding ts | none
    let (p,⟨.rp,_⟩ :: ⟨.lc,_⟩ :: ⟨.word "throw",_⟩ :: ⟨.word "new",false⟩ ::
      ⟨.word "Test262Error",_⟩ :: ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ⟨.semi,_⟩ :: ⟨.rc,_⟩ :: tail)
      ← path rest | none
    guard (x != p.root && unshadowed x)
    return (.enumerate p,tail)
  | _ => none

def throwing : Reader Assertion
  | ⟨.word ex,_⟩ :: ⟨.comma,_⟩ :: ⟨.word "function",_⟩ ::
      ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ⟨.lc,_⟩ :: ts => do
    guard (ex == "TypeError" || ex == "ReferenceError")
    let err ← Runtime.errorName ex
    if let some (t,⟨.rc,_⟩ :: after) := loop ts then
      return (.throws err t,← closeAssertion after)
    let (t,⟨.semi,_⟩ :: ⟨.rc,_⟩ :: after) ← assignment ts <|> term ts | none
    return (.throws err t,← closeAssertion after)
  | _ => none

def assertion : Reader Assertion
  | ⟨.dot,_⟩ :: ⟨.word method,_⟩ :: ⟨.lp,_⟩ :: ts => do
    if method == "throws" then throwing ts
    else
      guard (method == "sameValue" || method == "notSameValue")
      let (left,⟨.comma,_⟩ :: rest) ← term ts | none
      let (right,tail) ← term rest
      return (.same (method == "sameValue") left right,← closeAssertion tail)
  | ⟨.lp,_⟩ :: ts => do
    let (left,tail) ← term ts
    return (.same true left (.literal (.flag true)),← closeAssertion tail)
  | _ => none

end Parse

end JsProof.Test262.ModuleNamespace
