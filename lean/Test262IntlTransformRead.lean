import Test262IntlTagAliasRead

/-!
Read the canonicalization table, the nested loop of bases and suffixes,
or the negative loop with a diagnostic template on assert.throws.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTransform
open Values Objects


abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlTagAlias.lexAll
abbrev Pairs := IntlTagOrder.Rows
inductive Program where
  | table (rows : Pairs)
  | extend (bases extras : List Text)
  | invalid (xs : List Text)
  deriving Repr, DecidableEq, Lean.ToExpr

namespace Read
open PromiseMethod (take)
open IntlTagAlias.Read (list loop valid wrong result fails template entries)

def table (ts : Tokens) : Option Program := do
  let t ← take [.word "const",.word "testData",.eq,.lc] ts
  let (xs,t) ← IntlTagOrder.Read.literal 5 t
  let [] ← take (entries "tag" "canonical" ++ valid "canonical" ++
    result "tag" "canonical" ++ [.rc]) t | none
  return .table xs

def extend (ts : Tokens) : Option Program := do
  let (bases,t) ← list "valid" 9 ts
  let (extras,t) ← list "extraFields" 3 t
  let t ← take (loop "tag" "valid" ++ loop "extra" "extraFields" ++
    [.word "let",.word "actualTag",.eq,.word "tag",.plus,.word "extra",.semi]) t
  let [] ← take (valid "actualTag" ++ result "actualTag" "actualTag" ++ [.rc,.rc]) t | none
  return .extend bases extras

def invalid (ts : Tokens) : Option Program := do
  let (bad,t) ← list "invalid" 27 ts
  let t ← take (loop "tag" "invalid" ++ wrong "tag" true) t
  let t ← fails "tag" t
  let [] ← take [.comma,template "${tag}",.rp,.semi,.rc] t | none
  return .invalid bad

end Read

def parse (ts : Tokens) : Option Program :=
  match ts with
  | ⟨.word "const",_⟩::⟨.word "testData",_⟩::_ => Read.table ts
  | ⟨.word "const",_⟩::⟨.word "valid",_⟩::_ => Read.extend ts
  | ⟨.word "const",_⟩::⟨.word "invalid",_⟩::_ => Read.invalid ts
  | _ => none
end JsProof.Test262.IntlTransform
