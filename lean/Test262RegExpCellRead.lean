import Test262RegExpCellTerms

/-! Traverse the declaration at its textual position and retain the
name separately for ScriptDeclarationInstantiation. Reads before
declaration and redeclarations remain outside this profile. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCell
open RegExpNameScan (Tokens)
open RegExpSetSite (Language)
abbrev lexAll := RegExpSetScan.lexAll

def Parser.statements (m : Language α) : Nat → Option String → Tokens → Option Program
  | _,held,[] => some ⟨held,[]⟩
  | n+1,none,.word "var" :: .word name :: xs => do
    guard (Realm.scriptIdentifier name)
    match xs with
    | .semi :: ts => statements m n (some name) ts
    | .gt :: ts => do
      let (c,tail) ← assignment m ts
      let p ← statements m n (some name) tail
      return {p with body := c :: p.body}
    | _ => none
  | n+1,held,ts => do
    let (c,tail) ← command m held ts
    let p ← statements m n held tail
    return {p with body := c :: p.body}
  | _,_,_ => none

def read (m : Language α) (ts : Tokens) : Option Program := do
  let p ← Parser.statements m ts.length none ts
  guard (!p.body.isEmpty)
  return p

def parse := read language

end JsProof.Test262.RegExpCell
