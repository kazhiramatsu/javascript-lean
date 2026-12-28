import Test262RegExpSetObserve
import Test262RegExpSetScan

/-! The grammar admits bare literal statements and complete forms
of assert and assert.sameValue with literal arguments. Check inputs
and flags even when the statement never invokes a method. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpSetSite
open RegExpNameScan (Reader Tokens)
variable {α : Type}

def finish : Tokens → Option Tokens
  | .rp :: .semi :: ts | .comma :: .text _ :: .rp :: .semi :: ts => some ts
  | _ => none

def expectation (direct : Bool) : Tokens → Option (Bool × Tokens)
  | ts => do
    if direct then return (true,← finish ts)
    let .comma :: .word b :: rest := ts | none
    guard (b = "true" ∨ b = "false")
    return (decide (b = "true"),← finish rest)

def assertion (direct : Bool) : Reader Row
  | .literal p f :: .dot :: .word "test" :: .lp :: .text s :: .rp :: ts => do
    let (yes,tail) ← expectation direct ts
    return (⟨⟨p,f⟩,some (s,yes)⟩,tail)
  | _ => none

def row : Reader Row
  | .literal p f :: .semi :: ts => some (⟨⟨p,f⟩,none⟩,ts)
  | .word "assert" :: .lp :: ts => assertion true ts
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => assertion false ts
  | _ => none

def admissible (m : Language α) (r : Row) :=
  match m.compile r.source.pattern r.source.flags with
  | none => false
  | some p => match r.query with
    | none => true
    | some (s,_) => m.accepts p s

def rows (m : Language α) : Nat → Tokens → Option Program
  | _,[] => some []
  | n+1,ts => do
    let (c,tail) ← row ts
    guard (admissible m c)
    return c :: (← rows m n tail)
  | 0,_ => none

def parse (m : Language α) (ts : Tokens) : Option Program := do
  guard (!ts.isEmpty)
  rows m ts.length ts

theorem allowed {m : Language α} (ok : rows m n ts = some cs) :
    ∀ c ∈ cs, admissible m c = true := by
  induction n generalizing ts cs with
  | zero =>
    cases ts with
    | nil => cases ok;intro _ h;cases h
    | cons => cases ok
  | succ n ih =>
    cases ts with
    | nil => cases ok;intro _ h;cases h
    | cons a rest =>
      rw [rows] at ok <;> try simp
      obtain ⟨⟨c,t⟩,_,more⟩ := Objects.Assign.bind_some_iff.mp ok
      dsimp only [guard] at more
      split at more
      next valid =>
        obtain ⟨_,_,more'⟩ := Objects.Assign.bind_some_iff.mp more
        obtain ⟨cs,parsed,last⟩ := Objects.Assign.bind_some_iff.mp more'
        cases last
        intro entry h
        cases h with
        | head => exact valid
        | tail _ mem => exact ih parsed _ mem
      next => cases more

end JsProof.Test262.RegExpSetSite
