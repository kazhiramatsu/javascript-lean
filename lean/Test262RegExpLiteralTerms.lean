import Test262RegExpLiteralRun

/-! A single initialized text binding may occur as subject or
expected input. The later output, expected array and counter must
all be fresh. Replacing any of the four references changes the read. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpLiteral.Parser
open Objects
open Values (Text Datum)
open TypedArrayBrands (Reader Tokens)
open RegExpWord.Parser (fresh)
open RegExpArray.Parser (Names items brand property loop)
open BoxedMethod.Parser (literal)
open BigIntMethod.Parser (close)

abbrev Binding := Option (String × Text)

def names : Binding → List String
  | none => []
  | some (id,_) => [id]

def declare : Reader Binding
  | .word "var" :: .word name :: .gt :: .text s :: .semi :: ts => do
    guard (fresh [] name)
    return (some (name,s),ts)
  | ts => some (none,ts)

def variableText (b : Binding) (id : String) := do
  let (name,s) ← b
  if name = id then some s else none

theorem reference {id : String} : variableText b id = some s ↔ b = some (id,s) := by
  cases b with
  | none => constructor <;> intro h <;> cases h
  | some pair =>
    obtain ⟨name,v⟩ := pair
    dsimp only [variableText,Bind.bind,Option.bind]
    split
    next eq => subst name;constructor <;> intro h <;> cases h <;> rfl
    next ne => constructor <;> intro h <;> cases h;exact False.elim (ne rfl)

def subject (b : Binding) : Reader Text
  | .word name :: ts => do return (← variableText b name,ts)
  | .text s :: ts => some (s,ts)
  | _ => none

def datum (b : Binding) (ts : Tokens) : Option (Datum × Tokens) := do
  if let some (s,rest) := subject b ts then return (.text s,rest)
  literal ts

def array (b : Binding) (out : String) : Tokens → Option Goal
  | .word "var" :: .word want :: .gt :: .lb :: ts => do
    guard (fresh (out :: names b) want)
    let n := Names.mk none out want (b.map Prod.fst)
    let (entries,.semi :: .word a :: .dot :: .word "index" :: .gt :: ts) ←
      items ts.length ts | none
    let (index,.semi :: .word r :: .dot :: .word "input" :: .gt :: ts) ← literal ts | none
    guard (a = want ∧ r = want)
    let (s,.semi :: ts) ← subject b ts | none
    let (isArray,ts) ← brand out ts
    let ts ← property n "length" ts
    let ts ← property n "index" ts
    let ts ← property n "input" ts
    let [] ← loop n ts | none
    return .array ⟨entries,index,s,isArray⟩
  | _ => none

def field : Reader Key
  | .lb :: .decimal i :: .rb :: ts => do
    guard (i < Arrays.maxLength)
    return (Assign.indexKey i,ts)
  | .dot :: .word "input" :: ts => some (RegExpUnit.inputKey,ts)
  | .dot :: .word "index" :: ts => some (RegExpUnit.indexKey,ts)
  | .dot :: .word "length" :: ts => some (Assign.lengthKey,ts)
  | _ => none

def endCall (ts : Tokens) : Option Unit := do
  let [] ← close none ts | none
  return ()

def compare (b : Binding) (key : Option Key) : Tokens → Option Goal
  | .comma :: ts => do
    let (want,tail) ← datum b ts
    endCall tail
    return match key with
      | some k => .field k want
      | none => .same want
  | _ => none

def assertion (b : Binding) (out : String) : Tokens → Option Goal
  | .word "assert" :: .lp :: .bang :: .word name :: ts => do
    guard (name = out)
    endCall ts
    return .negated
  | .word "assert" :: .lp :: .word name :: ts => do
    guard (name = out)
    endCall ts
    return .same (.flag true)
  | .word "assert" :: .dot :: .word "notSameValue" :: .lp :: .word name ::
      .comma :: .word "null" :: ts => do
    guard (name = out)
    endCall ts
    return .found
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word name :: ts => do
    guard (name = out)
    if let some (k,tail) := field ts then compare b (some k) tail
    else compare b none ts
  | _ => none

def afterField (b : Binding) (out : String) (k : Key) : Tokens → Option Goal
  | .semi :: .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word name :: ts => do
    guard (name = out)
    compare b (some k) ts
  | _ => none

end JsProof.Test262.RegExpLiteral.Parser
