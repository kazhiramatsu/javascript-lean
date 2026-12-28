import Test262PrototypeChainRun

/-! Preserve inherited .hasOwnProperty calls when a Script var of the
same name shadows the global binding. Recognize a restricted try/catch
where the only potentially abrupt operation is an assignment. A fresh
Date created from a primitive String may be compared by identity.
Parsing leaves the implementation-dependent time value unobserved. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeChain
open DescriptorScripts (Statement localName)
open DescriptorScripts.Parser (Tokens Reader)
abbrev lexAll := SearchScripts.lexAll

def free : Lex.Kind → Bool
  | .word x => x != shadow
  | _ => true

def rename : Tokens → Tokens
  | .dot :: .word name :: ts => .dot :: .word name :: rename ts
  | .word "hasOwnProperty" :: ts => .word shadow :: rename ts
  | tok :: ts => tok :: rename ts
  | [] => []

theorem method_preserved (ts : Tokens) :
    rename (.dot :: .word "hasOwnProperty" :: ts) =
      .dot :: .word "hasOwnProperty" :: rename ts := rfl

theorem reference_renamed (ts : Tokens) :
    rename (.word "hasOwnProperty" :: ts) = .word shadow :: rename ts := rfl

def stamp : Reader Item
  | .word "var" :: .word x :: .gt :: .word "new" :: .word "Date" ::
    .lp :: .text _ :: .rp :: .semi :: ts => do
    guard (localName x)
    return (.regular (.declare x (some (.instance DescriptorView.Family.date.owner))),ts)
  | _ => none

def branches (index : String) : Nat → Reader (List Branch)
  | _, .rc :: ts => some ([],ts)
  | fuel+1, .word "if" :: .lp :: .word x :: .gt :: .gt :: .gt :: .text key ::
    .rp :: .lc :: .word marker :: .gt :: .word "true" :: .semi :: .rc :: ts => do
    guard (index == x && localName marker)
    let (rest,tail) ← branches index fuel ts
    return ((key,marker) :: rest,tail)
  | _,_ => none

def handler (ts : Tokens) : Option (List Item × Tokens) := do
  let (before,xs) := match stamp ts with
    | some (date,tail) => ([date],tail)
    | none => ([],ts)
  let (a,tail) ← DescriptorScripts.Parser.action xs
  let .semi :: .rc :: .word "catch" :: .lp :: .word err :: .rp :: .lc ::
    .word "assert" :: .lp :: .word name :: .word "instanceof" :: .word "TypeError" ::
    .rp :: .semi :: .rc :: after := tail | none
  guard (localName err && name == err)
  return (before ++ [.regular (.caught false a)],after)

def statement : Reader (List Item)
  | .word "try" :: .lc :: ts => handler ts
  | .word "for" :: .lp :: .word "var" :: .word x :: .word "in" :: .word obj ::
    .rp :: .lc :: ts => do
    guard (localName x && localName obj)
    let (tests,tail) ← branches x ts.length ts
    return ([.loop x obj tests],tail)
  | .word "var" :: .word x :: .gt :: .word "new" :: .word "Object" ::
    .lp :: .rp :: .semi :: ts => do
    guard (localName x)
    return ([.regular (.declare x (some .literal))],ts)
  | ts => do
    if let some (date,tail) := stamp ts then return ([date],tail)
    let (s,tail) ← DescriptorScripts.Parser.statement ts
    return ([.regular s],tail)

def sequence : Nat → Tokens → Option (List Item)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (x,rest) ← statement ts
    return x ++ (← sequence n rest)

def parse (tokens : Lex.Tokens) : Option (List Item) := do
  guard (DescriptorScripts.contiguous tokens)
  let ts := tokens.map Lex.Token.kind
  guard (ts.all free)
  let p ← sequence tokens.length (rename ts)
  guard (safe p)
  return p

theorem accepted_scope (ok : parse tokens = some p) :
    DescriptorScripts.contiguous tokens = true ∧
    (tokens.map Lex.Token.kind).all free = true ∧ safe p = true := by
  obtain ⟨boundary,more⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨names,rest⟩ := DescriptorScripts.guard_then.mp more
  obtain ⟨_,_,last⟩ := Objects.Assign.bind_some_iff.mp rest
  obtain ⟨valid,done⟩ := DescriptorScripts.guard_then.mp last
  cases done
  exact ⟨boundary,names,valid⟩

end JsProof.Test262.PrototypeChain
