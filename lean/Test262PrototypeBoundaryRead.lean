import Test262PrototypeBoundaryRun

/-! Read complete setup, function bodies, calls and assertions. The
legacy chain script resolves each identity before its final assertion. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeBoundary
open DescriptorScripts.Parser (Reader Tokens)
abbrev lexAll := SearchScripts.lexAll

def distinct : List String → Bool
  | [] => true
  | x::xs => DescriptorScripts.localName x && !xs.contains x && distinct xs

def reference : Reader Reference
  | .word "Object" :: .dot :: .word "prototype" :: rest => some (.objectProto,rest)
  | .word "null" :: rest => some (.null,rest)
  | _ => none

def posterior (name : String) : Tokens → Option (Option Reference)
  | [] => some none
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "Object" :: .dot ::
    .word "getPrototypeOf" :: .lp :: .word actual :: .rp :: .comma :: ts => do
    guard (name == actual)
    let (ref,[.rp,.semi]) ← reference ts | none
    return some ref
  | _ => none

def captureGetter : Reader (Option String)
  | .word "var" :: .word x :: .gt :: .word "Object" :: rest => do
    let .dot :: .word "get" :: .semi :: more ←
      PrototypeChange.descriptorInput (.word "Object" :: rest) | none
    return (some x,more)
  | ts => some (none,ts)

def thrower : Tokens → Option Tokens
  | .word "function" :: .lp :: .rp :: .lc :: .word "throw" :: .word "new" ::
    .word "Test262Error" :: .lp :: .rp :: .semi :: .rc :: more => some more
  | _ => none

def namedThrower : Reader (Option String)
  | .word "var" :: .word x :: .gt :: .word "function" :: body => do
    let .semi :: more ← thrower (.word "function" :: body) | none
    return (some x,more)
  | ts => some (none,ts)

def targetName : Reader (Option String)
  | .word "var" :: .word x :: .gt :: .lc :: .rc :: .semi :: more => some (some x,more)
  | ts => some (none,ts)

def targetTerm : Option String → Tokens → Option Tokens
  | none,.lc :: .rc :: rest => some rest
  | some x,.word y :: rest => do
    guard (x == y)
    return rest
  | _,_ => none

def handlerTerm : Option String → Tokens → Option Tokens
  | none,ts => thrower ts
  | some x,.word y :: rest => do
    guard (x == y)
    return rest
  | _,_ => none

def operandTerm : Reader Bool
  | .lc :: .rc :: tail => some (true,tail)
  | .word "null" :: tail => some (false,tail)
  | _ => none

def command (name : String) : Option String → Reader (Operation × Bool)
  | some getter,.word g :: .dot :: .word "call" :: .lp :: .word obj :: .rp ::
    .semi :: rest => do
    guard (g == getter && obj == name)
    return ((.getter,false),rest)
  | none,.word obj :: .dot :: .word "__proto__" :: .gt :: body => do
    guard (obj == name)
    let (fresh,.semi :: tail) ← operandTerm body | none
    return ((.assign,fresh),tail)
  | none,.word api :: .dot :: .word "setPrototypeOf" :: .lp ::
    .word obj :: .comma :: body => do
    guard ((api == "Object" || api == "Reflect") && obj == name)
    let (fresh,.rp :: .semi :: tail) ← operandTerm body | none
    return (((if api == "Object" then .object else .reflect),fresh),tail)
  | _,_ => none

def readCaught (ts : Tokens) : Option Code := do
  let (accessor,one) ← captureGetter ts
  let (named,two) ← namedThrower one
  let (target,.word "var" :: .word proxy :: .gt :: .word "new" :: .word "Proxy" ::
    .lp :: args) ← targetName two | none
  guard (distinct (proxy :: accessor.toList ++ named.toList ++ target.toList))
  let .comma :: .lc :: .word trap :: .colon :: fn ← targetTerm target args | none
  guard (trap == "getPrototypeOf" || trap == "setPrototypeOf")
  let .rc :: .rp :: .semi :: .word "assert" :: .dot :: .word "throws" :: .lp ::
    .word err :: .comma :: .word "function" :: .lp :: .rp :: .lc :: body ←
      handlerTerm named fn | none
  guard (err == "Test262Error" || err == "TypeError")
  let ((operation,fresh),.rc :: .rp :: .semi :: tail) ← command proxy accessor body | none
  return .caught ⟨operation,trap == "setPrototypeOf",named.isSome,fresh,
    err == "Test262Error",← posterior proxy tail⟩

def shadowReference (base proxy endNode : String) : Reader Reference
  | .word ref :: more => do
    if ref == base then return (.owner,more)
    if ref == proxy then return (.proxy,more)
    if ref == endNode then return (.leaf,more)
    reference (.word ref :: more)
  | _ => none

/-- Both forms compare object identity. The Boolean form can report a
    failed assertion without trying to stringify a cyclic prototype. -/
def identity (base proxy endNode : String) : Tokens → Option Reference
  | .comma :: ts => do
    let (ref,[.rp,.semi]) ← shadowReference base proxy endNode ts | none
    return ref
  | .gt :: .gt :: .gt :: ts => do
    let (ref,[.comma,.word "true",.rp,.semi]) ← shadowReference base proxy endNode ts | none
    return ref
  | _ => none

def readChain : Tokens → Option Code
  | .word "var" :: .word base :: .gt :: .lc :: .rc :: .semi ::
    .word "var" :: .word proxy :: .gt :: .word "new" :: .word "Proxy" :: .lp ::
    .word "Object" :: .dot :: .word "create" :: .lp :: .word fromBase :: .rp ::
    .comma :: .lc :: .rc :: .rp :: .semi :: .word "var" :: .word endNode ::
    .gt :: .word "Object" :: .dot :: .word "create" :: .lp :: .word fromProxy ::
    .rp :: .semi :: .word self :: .dot :: .word "__proto__" :: .gt :: .word to ::
    .semi :: .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "Object" ::
    .dot :: .word "getPrototypeOf" :: .lp :: .word observed :: .rp :: tail => do
    guard (distinct [base,proxy,endNode])
    guard (fromBase == base && fromProxy == proxy && self == base &&
      to == endNode && observed == base)
    return .shadow (← identity base proxy endNode tail)
  | _ => none

def reader (ts : Tokens) : Option Code :=
  readCaught ts <|> readChain ts

def restricted : Lex.Tokens → Bool
  | ⟨.gt,a,_⟩ :: ⟨.gt,b,_⟩ :: ⟨.gt,c,_⟩ :: ts =>
    decide (b = a+1 ∧ c = b+1) && restricted ts
  | ⟨.word "throw",_,_⟩ :: ⟨_,_,true⟩ :: _ => false
  | _::ts => restricted ts
  | [] => true

def parse (ts : Lex.Tokens) : Option (List Code) := do
  guard (restricted ts)
  return [← reader (ts.map Lex.Token.kind)]

theorem parsed (ok : parse ts = some p) :
    restricted ts = true ∧ ∃ c, reader (ts.map Lex.Token.kind) = some c ∧ p = [c] := by
  obtain ⟨boundary,more⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨c,read,done⟩ := Objects.Assign.bind_some_iff.mp more
  cases done
  exact ⟨boundary,c,read,rfl⟩

end JsProof.Test262.PrototypeBoundary
