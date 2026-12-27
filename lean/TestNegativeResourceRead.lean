import TestNegativeResourceGrammar

/-!
The resource projection handles only full declarations ending in an
explicit semicolon. It distinguishes identifier use from declaration syntax
by requiring same-line words, excluding the binary operators 'in' and
'instanceof' and declining any nonempty bracket expression. In particular,
using[key] = value is an ordinary indexed assignment.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.ResourceErrors

abbrev Input := List Char

private def startHead (raw : Input) : Option (Head × Input) := do
  let (a, tail) ← Scopes.ident raw
  if a.text = "using" then return (.ordinary a, tail)
  guard (a.text = "await")
  guard (!Scopes.lineBreak tail)
  let (u, rest) ← Scopes.ident tail
  guard (u.text = "using")
  return (.awaited a u, rest)

def head (raw : Input) : Option (Head × Input) := do
  let (kw, tail) ← startHead raw
  guard (!Scopes.lineBreak tail)
  return (kw, tail)

theorem same_line {raw kw tail} (seen : head raw = some (kw, tail)) :
    Scopes.lineBreak tail = false := by
  unfold head at seen
  cases first : startHead raw with
  | none => rw [first] at seen; cases seen
  | some pair =>
    obtain ⟨k, cs⟩ := pair
    rw [first] at seen
    change (do guard (!Scopes.lineBreak cs); return (k, cs)) = some (kw, tail) at seen
    cases split : Scopes.lineBreak cs with
    | true => rw [split] at seen; cases seen
    | false => rw [split] at seen; cases seen; exact split

private def atom (raw : Input) : Option Input :=
  Scopes.number raw <|> (Scopes.ident raw).map Prod.snd

private def init (raw : Input) : Option Input := do
  atom (← Scopes.punct "=" raw)

private def item (raw : Input) : Option (Binding × Input) := do
  if let some rest := Scopes.punct "[" raw then
    let value ← Scopes.punct "]" rest
    return (.emptyArray, ← init value)
  if let some value := Scopes.emptyBody raw then
    return (.emptyObject, ← init value)
  let (w, tail) ← Scopes.ident raw
  guard (!Names.reserved w.text)
  if let some more := init tail then return (.name w.text true, more)
  return (.name w.text false, tail)

def items : Nat → Input → Option (List Binding × Input)
  | 0, _ => none
  | n + 1, raw => do
    let (b, tail) ← item raw
    if let some more := Scopes.punct "," tail then
      let (bs, rest) ← items n more
      return (b :: bs, rest)
    return ([b], ← Scopes.punct ";" tail)

def declaration (ctx : Context) (raw : Input) : Option (Claim × Input) := do
  let (intro, tail) ← head raw
  let (bs, rest) ← items 16 tail
  return (⟨ctx, intro, bs⟩, rest)

theorem declaration_parts {ctx raw q rest} (h : declaration ctx raw = some (q, rest)) :
    ∃ tail, q.context = ctx ∧ head raw = some (q.head, tail) ∧
      Scopes.lineBreak tail = false ∧ items 16 tail = some (q.items, rest) := by
  unfold declaration at h
  cases intro : head raw with
  | none => rw [intro] at h; cases h
  | some pair =>
    obtain ⟨kw, tail⟩ := pair
    rw [intro] at h
    change (do let (bs, more) ← items 16 tail; return (Claim.mk ctx kw bs, more)) =
      some (q, rest) at h
    cases bindings : items 16 tail with
    | none => rw [bindings] at h; cases h
    | some pair =>
      obtain ⟨bs, more⟩ := pair
      rw [bindings] at h
      cases h
      exact ⟨tail, rfl, rfl, same_line intro, bindings⟩

private def block (ctx : Context) (raw : Input) : Option (Claim × Input) := do
  let body ← Scopes.punct "{" raw
  let (q, tail) ← declaration {ctx with site := .block} body
  return (q, ← Scopes.punct "}" tail)

private def clause (raw : Input) : Option (Site × Input) := do
  let subject ← Scopes.punct "(" (← Scopes.keyword "switch" raw)
  let openBody ← Scopes.punct ")" (← atom subject)
  let start ← Scopes.punct "{" openBody
  if let some cs := Scopes.keyword "case" start then
    return (.caseClause, ← Scopes.punct ":" (← atom cs))
  let tail ← Scopes.keyword "default" start
  return (.defaultClause, ← Scopes.punct ":" tail)

private def switchBody (ctx : Context) (raw : Input) : Option (Claim × Input) := do
  let (slot, body) ← clause raw
  let (q, tail) ← block ctx body <|> declaration {ctx with site := slot} body
  let closer ← match Scopes.keyword "break" tail with
    | some semi => Scopes.punct ";" semi
    | none => some tail
  return (q, ← Scopes.punct "}" closer)

private def statement (ctx : Context) (raw : Input) : Option (Claim × Input) :=
  declaration ctx raw <|> block ctx raw <|> switchBody ctx raw

private def functionHead (raw : Input) : Option (Context × Input) := do
  let leading := Scopes.keyword "async" raw
  let fn := leading.getD raw
  guard (!leading.isSome || !Scopes.lineBreak fn)
  let nameStart ← Scopes.keyword "function" fn
  let name := Scopes.ident nameStart
  let body ← Scopes.bodyStart ((name.map Prod.snd).getD nameStart)
  return (⟨.functionBody, leading.isSome, name.isSome⟩, body)

private def functionBody (raw : Input) : Option (Claim × Input) := do
  let (ctx, body) ← functionHead raw
  let (q, tail) ← statement ctx body
  return (q, ← Scopes.punct "}" tail)

private def trailer (tail : Input) : Bool :=
  let rest := Header.trim tail
  rest.isEmpty || (Header.takeText "$DONOTEVALUATE();" rest).any
    fun final => (Header.trim final).isEmpty

def recognize (raw : Input) : Option Claim := do
  let (q, tail) ← functionBody raw <|> statement ⟨.script, false, true⟩ raw
  guard (trailer tail)
  return q

end JsProof.Test262.Negative.ResourceErrors
