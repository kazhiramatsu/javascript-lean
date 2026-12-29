import ObjectJSONQuote
import Test262ArraySearchSyntax

/-! A restricted entry point for the ASCII Script scanner. Source with
non-ASCII bytes is admitted only inside quoted literals. The original
literal and its proposed ASCII spelling must both decode to the same
UTF-16 units, including isolated surrogates. This profile has no
Directive Prologue, template literals or regular expression literals. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.QuotedSearch
open Values

def spell (q : Char) (units : Text) : List Char :=
  units.flatMap (fun u =>
    if 32 ≤ u ∧ u < 127 ∧ u ≠ q.toNat ∧ u ≠ 92 then [Char.ofNat u]
    else (Objects.JSONWrite.escape u).map Char.ofNat) ++ [q]

def rewrite (q : Char) (tail : List Char) : Option (List Char × List Char) := do
  let (units,rest) ← Text.quoted q tail
  let spelling := spell q units
  if Text.quoted q spelling = some (units, []) then some (spelling,rest) else none

theorem same_units {q : Char} {tail spelling rest : List Char}
    (ok : rewrite q tail = some (spelling,rest)) :
    ∃ units, Text.Characters q tail units rest ∧ Text.Characters q spelling units [] := by
  unfold rewrite at ok
  cases raw : Text.quoted q tail with
  | none => rw [raw] at ok; cases ok
  | some p =>
    obtain ⟨units,cs⟩ := p
    rw [raw] at ok
    change (if Text.quoted q (spell q units) = some (units, []) then
      some (spell q units,cs) else none) = _ at ok
    by_cases valid : Text.quoted q (spell q units) = some (units, [])
    · rw [ite_eq_left valid] at ok
      cases ok
      exact ⟨units,(Text.quoted_iff.mp raw).2,(Text.quoted_iff.mp valid).2⟩
    · rw [ite_eq_right valid] at ok
      cases ok

inductive Mode where
  | code | line | block

def scan : Nat → Mode → List Char → List Char → Option String
  | _,.block,[],_ => none
  | _,_,[],rev => some (String.ofList rev.reverse)
  | 0,_,_::_,_ => none
  | n+1,.code,'/'::'/'::rest,rev => scan n .line rest ('/'::'/'::rev)
  | n+1,.code,'/'::'*'::rest,rev => scan n .block rest ('*'::'/'::rev)
  | n+1,.code,q::tail,rev => do
    if q = '\'' ∨ q = '"' then
      let (s,rest) ← rewrite q tail
      scan n .code rest (s.reverse ++ q::rev)
    else
      guard (q.toNat < 128)
      scan n .code tail (q::rev)
  | n+1,.block,'*'::'/'::rest,rev => scan n .code rest ('/'::'*'::rev)
  | n+1,.block,c::tail,rev => do
    guard (c.toNat < 128)
    scan n .block tail (c::rev)
  | n+1,.line,c::tail,rev => do
    guard (c.toNat < 128)
    scan n (if c = '\n' ∨ c = '\r' then .code else .line) tail (c::rev)

def ascii (body : String) : Option String :=
  let cs := bytes body
  if cs.all (fun c => c.toNat < 128) then some body
  else scan cs.length .code cs []

def lexAll (body : String) : Result Lex.Tokens := do
  let some s := ascii body | reject "syntax" "expected ASCII source outside quoted values"
  SearchScripts.lexAll s

theorem lexed {body s : String} {ts : Lex.Tokens}
    (norm : ascii body = some s) (tokens : SearchScripts.lexAll s = .ok ts) :
    lexAll body = .ok ts := by
  unfold lexAll
  rw [norm]
  exact tokens

end JsProof.Test262.QuotedSearch
