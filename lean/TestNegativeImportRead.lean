import TestNegativeImportGrammar
import TestNegativeImportLex

/-! Recognize one import site inside a restricted, balanced Script context.
Every recognizer returns the untouched suffix. The outermost rule requires
the end of the token stream. Unknown contexts yield no evidence. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.Imports

private abbrev Input := List T
private abbrev Reader (α : Type) := Input → Option (α × Input)

private def optionalSemi : Input → Input
  | .semi :: rest => rest
  | rest => rest

private def atomic : Input → Option Input
  | .word _ :: rest | .atom :: rest => some rest
  | .lc :: .rc :: rest | .lb :: .rb :: rest => some rest
  | .lb :: .word _ :: .rb :: rest | .lb :: .atom :: .rb :: rest => some rest
  | _ => none

-- Inside a nested scope, even 'yield' might be a YieldExpression. Only
-- certify a restricted Yield identifier directly at the Script level.
private def item (top : Bool) : Reader Item
  | .rest :: ts => do return (.spread, ← atomic ts)
  | .word "yield" :: ts => some (if top then .yieldName else .expression,ts)
  | ts => do return (.expression, ← atomic ts)

private def items (top : Bool) : Nat → List Item → Reader (List Item)
  | _, rev, .rp :: rest => some (rev.reverse, rest)
  | 0, _, _ => none
  | n+1, rev, ts => do
    let (arg, more) ← item top ts
    match more with
    | .comma :: tail => items top n (arg :: rev) tail
    | .rp :: tail => return ((arg :: rev).reverse, tail)
    | _ => none

private def path (acc : List String) : Input → List String × Input
  | .dot :: .word s :: rest => path (s :: acc) rest
  | rest => (acc.reverse, rest)

private def useOf (p : Site) : Reader Site
  | .update :: ts => do
    guard (p.use = .value)
    return ({ p with use := .update },ts)
  | .assign :: ts | .compound :: ts => do
    guard (p.use = .value)
    return ({ p with use := .assign }, ← atomic ts)
  | rest => some (p,rest)

private def call (top : Bool) (use : Use) (escaped : Bool) (ts : Input) :
    Option (Site × Input) := do
  let (selector, more) := path [] ts
  match more with
  | .lp :: rest =>
    let (args, suffix) ← items top 8 [] rest
    let (fields, tail) := path [] suffix
    useOf ⟨escaped,selector,some args,use,!fields.isEmpty⟩ tail
  | _ => return (⟨escaped,selector,none,use,false⟩, more)

private def expression (top : Bool) (use : Use) : Reader Site
  | .word "import" :: ts => call top use false ts
  | .escapedImport :: ts => call top use true ts
  | _ => none

private def block (sub : Reader Site) (ts : Input) : Option (Site × Input) := do
  let (site, more) ← sub ts
  let .rc :: rest := optionalSemi more | none
  return (site,rest)

private def group (sub : Reader Site) (ts : Input) : Option (Site × Input) := do
  let (site, .rp :: rest) ← sub ts | none
  return (site,rest)

private def condition : Input → Option Input
  | .lp :: .bang :: more | .lp :: more => do
    let .rp :: rest ← atomic more | none
    return rest
  | _ => none

private def functionBody (sub : Reader Site) : Reader Site
  | .star :: .word _ :: .lp :: .rp :: .lc :: more
  | .word _ :: .lp :: .rp :: .lc :: more => block sub more
  | _ => none

private def binding (sub : Reader Site) (ts : Input) : Option (Site × Input) :=
  match ts with
  | .word _ :: .assign :: rest =>
    match atomic rest with
    | some (.semi :: more) => sub more
    | _ => sub rest
  | _ => none

private def conditional (sub : Reader Site) (ts : Input) : Option (Site × Input) := do
  match ← condition ts with
  | .lc :: .rc :: .word "else" :: tail => sub tail
  | rest => sub rest

private def withBody (sub : Reader Site) : Reader Site
  | .lp :: .lc :: .rc :: .rp :: rest => sub rest
  | .lp :: rest => do
    let (p,.lc :: .rc :: more) ← group sub rest | none
    return (p,more)
  | _ => none

private def focus : Nat → Bool → Reader Site
  | 0, _, _ => none
  | n+1, top, ts =>
    let sub := focus n false
    match ts with
    | .lc :: rest => block sub rest
    | .lp :: .rp :: .arrow :: rest
    | .word "async" :: .lp :: .rp :: .arrow :: rest => sub rest
    | .lp :: rest => group sub rest
    | .word "function" :: rest
    | .word "async" :: .word "function" :: rest => functionBody sub rest
    | .word "let" :: rest | .word "const" :: rest | .word "var" :: rest => binding sub rest
    | .word "if" :: rest => conditional sub rest
    | .word "while" :: rest => (condition rest).bind sub
    | .word "do" :: rest => do
      let (p,.word "while" :: tail) ← sub rest | none
      return (p,← condition tail)
    | .word "with" :: rest => withBody sub rest
    | .word "return" :: rest | .word "await" :: rest | .word "typeof" :: rest
    | .word _ :: .colon :: rest | .word _ :: .update :: .semi :: rest => sub rest
    | .word "new" :: rest => expression top .construct rest
    | .update :: rest => expression top .update rest
    | _ => expression top .value ts

def isolate (ts : List T) : Option Site := do
  let (site,rest) ← focus 24 true ts
  guard (optionalSemi rest).isEmpty
  return site

def recognize (cs : List Char) : Option Site :=
  (scan 128 cs).bind isolate

theorem recognize_scanned {cs site} (h : recognize cs = some site) :
    ∃ ts, Scanned cs ts ∧ isolate ts = some site := by
  unfold recognize at h
  cases lex : scan 128 cs with
  | none => rw [lex] at h; cases h
  | some ts =>
    rw [lex] at h
    exact ⟨ts,scan_sound lex,h⟩

end JsProof.Test262.Negative.Imports
