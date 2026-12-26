import TestNegativeHeader
import TestNegativeNames

/-! Tokens for a restricted Script expression context. Skip only complete
trivia. In particular, apparent import calls inside strings are not tokens.
The slash token is recognized only in a compound assignment. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.Imports

local instance (priority := high) : BEq Char := ⟨fun a b => decide (a = b)⟩

inductive T where
  | word (text : String)
  | escapedImport | atom | lp | rp | lb | rb | lc | rc
  | dot | rest | comma | semi | colon | star | bang
  | arrow | assign | compound | update
  deriving Repr, DecidableEq

private def quoteEnd (quote : Char) : (cs : List Char) → Option (Tail cs)
  | [] => none
  | c :: cs =>
    if c == quote then some (skip c (here cs))
    else if c == '\\' || Header.separator c cs then none
    else (quoteEnd quote cs).map (skip c)

private def numberEnd : (cs : List Char) → Tail cs
  | [] => here []
  | c :: cs =>
    if '0' ≤ c && c ≤ '9' then skip c (numberEnd cs)
    else here (c :: cs)

def token (c : Char) (cs : List Char) : Option (T × Tail cs) :=
  match c, cs with
  | '(', cs => some (.lp, here cs)
  | ')', cs => some (.rp, here cs)
  | '[', cs => some (.lb, here cs)
  | ']', cs => some (.rb, here cs)
  | '{', cs => some (.lc, here cs)
  | '}', cs => some (.rc, here cs)
  | ',', cs => some (.comma, here cs)
  | ';', cs => some (.semi, here cs)
  | ':', cs => some (.colon, here cs)
  | '!', cs => some (.bang, here cs)
  | '.', '.' :: '.' :: more => some (.rest, skip '.' (skip '.' (here more)))
  | '.', cs => some (.dot, here cs)
  | '=', '>' :: more => some (.arrow, skip '>' (here more))
  | '=', '=' :: _ => none
  | '=', cs => some (.assign, here cs)
  | '+', '+' :: more => some (.update, skip '+' (here more))
  | '-', '-' :: more => some (.update, skip '-' (here more))
  | '>', '>' :: '>' :: '=' :: more =>
    some (.compound, skip '>' (skip '>' (skip '=' (here more))))
  | '>', '>' :: '=' :: more => some (.compound, skip '>' (skip '=' (here more)))
  | '<', '<' :: '=' :: more => some (.compound, skip '<' (skip '=' (here more)))
  | '*', '*' :: '=' :: more => some (.compound, skip '*' (skip '=' (here more)))
  | '+', '=' :: more
  | '-', '=' :: more
  | '/', '=' :: more
  | '*', '=' :: more
  | '%', '=' :: more
  | '&', '=' :: more
  | '|', '=' :: more
  | '^', '=' :: more =>
    some (.compound, skip '=' (here more))
  | '*', cs => some (.star, here cs)
  | '\'', cs => do return (.atom, ← quoteEnd '\'' cs)
  | '"', cs => do return (.atom, ← quoteEnd '"' cs)
  | c, cs => do
    if '0' ≤ c && c ≤ '9' then return (.atom, numberEnd cs)
    let (spelling, tail) ← Names.readName c cs
    if !spelling.escaped then return (.word spelling.text, tail)
    guard (spelling.text = "import")
    return (.escapedImport, tail)

-- Each step consumes one non-trivia byte and a (possibly empty) suffix
-- of that token. Running out of fuel cannot manufacture a final token.
def scan : Nat → List Char → Option (List T)
  | 0, _ => none
  | fuel + 1, input =>
    match Header.trim input with
    | [] => some []
    | c :: cs => do
      let (t, tail) ← token c cs
      return t :: (← scan fuel tail.rest)

inductive Scanned : List Char → List T → Prop where
  | done : Header.trim cs = [] → Scanned cs []
  | next {c : Char} {cs more ts t} {tail : Tail more} :
    Header.trim cs = c :: more → token c more = some (t,tail) →
    Scanned tail.rest ts → Scanned cs (t :: ts)

theorem scan_sound {fuel cs ts} (h : scan fuel cs = some ts) : Scanned cs ts := by
  induction fuel generalizing cs ts with
  | zero => cases h
  | succ fuel ih =>
    unfold scan at h
    cases step : Header.trim cs with
    | nil => rw [step] at h; cases h; exact .done step
    | cons c more =>
      simp only [step] at h
      cases found : token c more with
      | none => rw [found] at h; cases h
      | some pair =>
        obtain ⟨t, tail⟩ := pair
        rw [found] at h
        cases rest : scan fuel tail.rest with
        | none => simp [rest] at h
        | some us =>
          simp [rest] at h
          subst ts
          exact .next step found (ih rest)

theorem Scanned.covered {cs ts} (h : Scanned cs ts) :
    ∃ n, scan n cs = some ts := by
  induction h with
  | done step => exact ⟨1, by simp [scan,step]⟩
  | next step found _ ih =>
    obtain ⟨fuel,rest⟩ := ih
    exact ⟨fuel + 1, by simp [scan,step,found,rest]⟩

end JsProof.Test262.Negative.Imports
