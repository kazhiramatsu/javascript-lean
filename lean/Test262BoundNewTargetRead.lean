import Test262BoundNewTargetRun

/-! The reader retains declaration order as constructor identity.
Every name resolves against the preceding declarations. All calls
and both observations must consume the complete script. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundNewTarget
open DescriptorScripts.Parser (Tokens Reader)

abbrev lexAll := SearchScripts.lexAll

def fresh (capture : String) (known : List String) (x : String) : Bool :=
  DescriptorScripts.localName x && x != "arguments" && x != "eval" &&
    x != capture && !known.contains x

def lookupName (x : String) : List String → Option Nat
  | [] => none
  | y::ys => if x == y then some 0 else (lookupName x ys).map Nat.succ

def chain (capture : String) : Nat → String → List String → Reader (List String)
  | 0,_,_,_ => none
  | n+1,prior,known,
    .word "var" :: .word x :: .gt :: .word y :: .dot :: .word "bind" :: .lp :: .rp :: .semi :: ts => do
      guard (fresh capture known x && y == prior)
      chain capture n x (known ++ [x]) ts
  | _+1,_,known,ts => some (known,ts)

def supplied (names : List String) : Reader Form
  | .rp :: .semi :: ts => some (.reflect none,ts)
  | .comma :: .word n :: .rp :: .semi :: ts => do
    return (.reflect (some (← lookupName n names)),ts)
  | _ => none

def invoke (names : List String) : Reader (Nat × Form)
  | .word "new" :: .word x :: .lp :: .rp :: .semi :: ts => do
    return ((← lookupName x names,.direct),ts)
  | .word "Reflect" :: .dot :: .word "construct" :: .lp :: .word x :: .comma ::
    .lb :: .rb :: ts => do
    let (form,rest) ← supplied names ts
    return ((← lookupName x names,form),rest)
  | _ => none

def compared (lhs : String) : Reader String
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word x :: .comma ::
    .word y :: .rp :: .semi :: ts => do
    guard (x == lhs)
    return (y,ts)
  | _ => none

def owner (instanceName : String) : Tokens → Option String
  | [.word "assert",.dot,.word "sameValue",.lp,.word "Object",.dot,.word "getPrototypeOf",
    .lp,.word x,.rp,.comma,.word y,.dot,.word "prototype",.rp,.semi] => do
    guard (x == instanceName)
    return y
  | _ => none

def reader : Tokens → Option Code
  | .word "var" :: .word capture :: .semi :: .word "function" :: .word fn ::
    .lp :: .rp :: .lc :: .word dst :: .gt :: .word "new" :: .dot :: .word "target" ::
    .semi :: .rc :: ts => do
    guard (fresh "" [] capture && fresh capture [] fn && dst == capture)
    let (names,.word "var" :: .word obj :: .gt :: next) ← chain capture (ts.length+1) fn [fn] ts
      | none
    guard (fresh capture names obj)
    let ((d,form),rest) ← invoke names next
    let (seen,ending) ← compared capture rest
    let observed ← lookupName seen names
    let proto ← owner obj ending
    let ref ← if proto == "Object" then some none else (lookupName proto names).map some
    return ⟨Assignments.ascii fn,names.length-1,d,form,observed,ref⟩
  | _ => none

def parse (ts : Lex.Tokens) : Option (List Code) := do
  return [← reader (ts.map Lex.Token.kind)]

theorem parsed (ok : parse ts = some p) :
    ∃ c, reader (ts.map Lex.Token.kind) = some c ∧ p = [c] := by
  obtain ⟨c,which,eq⟩ := Objects.Assign.bind_some_iff.mp ok
  cases eq
  exact ⟨c,which,rfl⟩

end JsProof.Test262.BoundNewTarget
