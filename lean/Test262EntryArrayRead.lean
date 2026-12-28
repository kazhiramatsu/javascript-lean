import Test262EntryArraySyntax

set_option backward.match.sparseCases false
namespace JsProof.Test262.EntryArray
open DescriptorScripts.Parser (Reader Tokens)
open Assignments (ascii)
abbrev lexAll := SearchScripts.lexAll

def finish : Tokens → Option Tokens
  | .comma :: .text _ :: .rp :: .semi :: ts | .rp :: .semi :: ts => some ts
  | _ => none

def same (init : Init) (name : String) : Reader Test
  | .word "Object" :: .dot :: .word "getPrototypeOf" :: .lp :: .word x :: .rp ::
    .comma :: .word "Object" :: .dot :: .word "prototype" :: ts => do
    guard (name == x)
    return (.prototype,← finish ts)
  | .word "Object" :: .dot :: .word "keys" :: .lp :: .word x :: .rp ::
    .dot :: .word "length" :: .comma :: .decimal n :: ts => do
    guard (name == x && n ≤ 9007199254740991)
    return (.count n,← finish ts)
  | .word x :: ts => do
    guard (name == x)
    let (k,.comma :: more) ← member init ts | none
    let (v,rest) ← valueTerm more
    return (.read k v,← finish rest)
  | _ => none

def assertion (init : Init) (name : String) : Reader Test
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: more => same init name more
  | .word "assert" :: .dot :: .word "compareArray" :: .lp :: .word "Object" :: .dot ::
    .word "getOwnPropertyNames" :: .lp :: .word x :: .rp :: .comma :: .lb :: ts => do
    guard (name == x)
    let (xs,more) ← strings ts
    return (.names xs,← finish more)
  | _ => none

def assertions (init : Init) (name : String) : Nat → Tokens → Option (List Test)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,ts => do
    let (first,more) ← assertion init name ts
    return first :: (← assertions init name fuel more)

def attributes : DescriptorScripts.Expr → Option (List Values.Text)
  | .literal => some []
  | .field prior field (.scalar (.constant (.flag _))) => do
    guard (["enumerable","configurable","writable"].any (fun x => decide (ascii x = field)))
    let names ← attributes prior
    guard (!names.contains field)
    return field :: names
  | _ => none

def evidence (init : Init) (xs : List Entry) (name : String) (ts : Tokens) : Option Code := do
  match ts with
  | .word "verifyProperty" :: _ =>
    let .plain := init | none
    let (stmt,[]) ← DescriptorScripts.Parser.statement ts | none
    let .verify (.name x) (.scalar (.constant (.text k))) expected false := stmt | none
    let names ← attributes expected
    guard (x == name && DescriptorScripts.ordinaryName k && !names.isEmpty)
    return .verify xs name stmt
  | _ =>
    let tests ← assertions init name (ts.length+1) ts
    guard (!tests.isEmpty)
    return .inspect init xs tests

def returningScript (ts : Tokens) : Option Code := do
  let (init,more) ← setup ts
  let (alias,.word "var" :: .word name :: .gt :: .word "Object" :: .dot ::
    .word "fromEntries" :: .lp :: input) ← binding init more | none
  guard (fresh (name :: init.variableName.toList ++ (alias.map Prod.fst).toList))
  let (xs,.rp :: .semi :: rest) ← argument init alias input | none
  evidence init xs name rest

def throwsScript (api : Values.Text) : Tokens → Option Code
  | [.rp,.semi,.rc,.rp,.semi] => some (.missing api)
  | ts => do
    let (xs,[.rp,.semi,.rc,.rp,.semi]) ← array .plain ts | none
    return .rejected api xs

def reader : Tokens → Option Code
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "typeof" ::
    .word "Object" :: .dot :: .word "fromEntries" :: .comma :: .text api :: .rp :: .semi ::
    .word "assert" :: .dot :: .word "throws" :: .lp :: .word "TypeError" :: .comma ::
    .word "function" :: .lp :: .rp :: .lc :: .word "Object" :: .dot ::
    .word "fromEntries" :: .lp :: ts => throwsScript api ts
  | ts => returningScript ts

def restricted : Lex.Tokens → Bool
  | ⟨.word "throw",_,_⟩ :: ⟨_,_,true⟩ :: _
  | ⟨.word "return",_,_⟩ :: ⟨_,_,true⟩ :: _ => false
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

end JsProof.Test262.EntryArray
