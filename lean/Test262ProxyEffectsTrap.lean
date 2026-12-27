import Test262ProxyEffectsTerms

/-!
The trap reader resolves the target and property formals and refuses
shadowed outer counters, unparsed statements and line-broken returns.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyEffects
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open ProtoRealm.Read (take word name Reader)
open ProxyOrigin.Read (stringKey literal sameLine putField params formal init reserve varTarget member distinct)

def increment (x : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word x] ts
  sameLine t
  take [.increment,.semi] t

def counted (xs : List String) (x : String) (ts : Tokens) : Option (Before × Tokens) := do
  let t ← take [.word "Object",.dot] ts
  if let some rest := take [.word "preventExtensions",.lp] t then
    let t ← formalAt xs 0 rest
    return (.preventCount,← increment x (← take [.rp,.semi] t))
  let t ← formalAt xs 0 (← take [.word "defineProperty",.lp] t)
  let t ← formalAt xs 1 (← take [.comma] t)
  let (d,t) ← ProxyOrigin.Read.descriptor (← take [.comma] t)
  return (.defineCount d,← increment x (← take [.rp,.semi] t))

def prefixEffect (xs : List String) (r : Register) (t : Tokens) : Option (Before × Tokens) := do
  let x ← visible xs r
  match r with
  | .flag _ => return (.mark,← take [.word x,.eq,.word "true",.semi] t)
  | .counter _ => counted xs x t
  | _ => none

def checkObject (xs : List String) (t : Tokens) : Option Tokens := do
  let t ← formalAt xs 0 (← take [.word "Object",.dot,.word "isExtensible",.lp] t)
  take [.rp] t

def branch (xs : List String) (ts : Tokens) : Option Tokens := do
  let t ← checkObject xs (← take [.word "if",.lp] ts)
  let t ← take [.rp,.lc,.word "return"] t
  sameLine t
  let t ← take [.number 1,.semi,.rc,.word "else",.lc,.word "return"] t
  sameLine t
  take [.number 0,.semi,.rc,.rc] t

-- Object IDs in a direct target accessor only encode presence. A temporary
-- must not contribute another accessor identity or a fresh symbol that
-- could be compared against that target during descriptor compatibility.
def dataTarget : Target → Bool
  | .ordinary _ props => props.all fun p => match p.2 with
    | .primitive _ => true
    | _ => false
  | .callable _ => false

def dataChange : Change → Bool
  | .define _ d => !d.accessor
  | .prevent => true

def temporary (xs : List String) (ts : Tokens) : Option (Reply × Tokens) := do
  let ((x,obj),t) ← varTarget ts
  guard (dataTarget obj && !(xs.contains x))
  let (edits,t) := (edit x none t).getD ([],t)
  guard (edits.all dataChange)
  let t ← take [.word "return"] t
  sameLine t
  let t ← take [.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp,.word x,.comma] t
  let (chosen,t) ← match stringKey t with
    | some (k,rest) => pure (some k,rest)
    | none => do pure (none,← formalAt xs 1 t)
  return (.localOwn obj edits chosen,← take [.rp,.semi,.rc] t)

def outcome (xs : List String) (r : Register) (ts : Tokens) : Option (Reply × Tokens) := do
  if let some rest := branch xs ts then return (.extensible true,rest)
  if let some rest := take [.rc] ts then return (.scalar .undef,rest)
  let t ← take [.word "return"] ts
  if let some rest := take [.semi,.rc] t then return (.scalar .undef,rest)
  sameLine t
  if let some rest := take [.lb] t then
    let sym := match r with
      | .symbol _ => visible xs r
      | _ => none
    let (values,t) ← elements sym 17 [] rest
    return (.keys values,← take [.semi,.rc] t)
  if let some (v,t) := literal t then return (.scalar v,← take [.semi,.rc] t)
  if let some (d,t) := ProxyOrigin.Read.descriptor t then
    return (.descriptor d,← take [.semi,.rc] t)
  if let some rest := checkObject xs t then return (.extensible false,← take [.semi,.rc] rest)
  let t ← formalAt xs 0 (← take [.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp] t)
  let t ← formalAt xs 1 (← take [.comma] t)
  return (.currentOwn,← take [.rp,.semi,.rc] t)

def trap (r : Register) (ts : Tokens) : Option (Trap × Tokens) := do
  let (x,t) ← word (← take [.lc] ts)
  let method ← ProxyOrigin.Method.ofName x
  let (xs,t) ← params 6 [] (← take [.colon,.word "function",.lp] t)
  let (before,answer,t) ← match temporary xs t with
    | some (answer,rest) => pure (Before.quiet,answer,rest)
    | none => do
      let (before,t) := (prefixEffect xs r t).getD (.quiet,t)
      let (answer,t) ← outcome xs r t
      pure (before,answer,t)
  let t := (take [.comma] t).getD t
  return (⟨method,before,answer⟩,← take [.rc] t)

def varTrap (r : Register) (ts : Tokens) : Option ((String × Trap) × Tokens) := do
  let (x,t) ← init ts
  let (h,t) ← trap r t
  return ((x,h),← take [.semi] t)

def varDescriptor (ts : Tokens) : Option ((String × Fields) × Tokens) := do
  let (x,t) ← init ts
  let (d,t) ← ProxyOrigin.Read.descriptor t
  return ((x,d),← take [.semi] t)

end Read
end JsProof.Test262.ProxyEffects
