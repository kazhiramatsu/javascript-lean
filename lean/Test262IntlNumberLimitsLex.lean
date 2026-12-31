import Test262IntlLocaleCut
import Test262PromiseMethodLex

/-!
A decimal or nondecimal integer string consumes both quotes.
The token payload is (value * 32 + radix). Ordinary numeric tokens
are forbidden in this grammar, so an unquoted Number cannot appear
in place of a string. No unquoting, Unicode escapes or sign is allowed
inside these digit sequences. Unary string negation uses a separate
concatenation expression.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlNumberLimits
open Values


open JsProof.Test262.Runtime (Lexeme)
open Runtime.Lex (Part)
abbrev Tokens := Runtime.Tokens
abbrev Raw := List Char
abbrev Words := List Lexeme

def digit (b : Nat) (c : Char) : Option Nat :=
  let k := c.toNat
  if 48 ≤ k ∧ k ≤ 57 then
    if k-48 < b then some (k-48) else none
  else if 97 ≤ k ∧ k ≤ 102 then
    if k-87 < b then some (k-87) else none
  else none

def more (b : Nat) : Nat → Nat → Raw → Option (Nat × Raw)
  | 0,_,_ | _,_,[] => none
  | fuel+1,x,c::cs => if c = '"' then some (x,cs)
    else do
      let y ← digit b c
      more b fuel (x*b+y) cs

def radix : Raw → Nat × Raw
  | '0'::'b'::ds => (2,ds)
  | '0'::'o'::ds => (8,ds)
  | '0'::'x'::ds => (16,ds)
  | ds => (10,ds)

def integer (raw : Raw) : Option (Part × Raw) := do
  let (b,c::cs) := radix raw | none
  let d ← digit b c
  let (n,t) ← more b 1024 d cs
  return (.symbol (.number (n*32+b)),t)

def ordinary (line : Bool) (c : Char) (cs : Raw) : Option (Part × Raw) := do
  let (part,t) ← PromiseMethod.extra line c cs
  if let .symbol (.number _) := part then none
  else return (part,t)

def next : IntlLocaleCut.Step := fun line c cs =>
  if c = '"' ∧ cs.head?.any JsProof.digit then integer cs
  else ordinary line c cs

def lexAll := IntlLocaleCut.lexAll next

inductive Digits (b : Nat) : Nat → Raw → Nat → Raw → Prop where
  | endQuote : Digits b x ('"'::tail) x tail
  | next : digit b c = some d → d < b → Digits b (x*b+d) cs n tail →
      Digits b x (c::cs) n tail

def Numeral (x : Raw) (v : Nat) (tail : Raw) : Prop :=
  ∃ b c cs d n, radix x = (b,c::cs) ∧ digit b c = some d ∧ d < b ∧
    Digits b d cs n tail ∧ v = n*32+b

theorem digit_lt {b c d} (ok : digit b c = some d) : d < b := by
  dsimp only [digit] at ok
  split at ok
  · split at ok <;> cases ok
    assumption
  · split at ok
    · split at ok <;> cases ok
      assumption
    · cases ok

theorem digits {b k x s n tail} (ok : more b k x s = some (n,tail)) :
    Digits b x s n tail := by
  induction k generalizing x s with
  | zero => cases ok
  | succ k ih =>
    cases s with
    | nil => cases ok
    | cons c cs =>
      rw [more] at ok
      split at ok
      next eq => cases eq;cases ok;exact .endQuote
      next _ =>
        cases found : digit b c with
        | none => rw [found] at ok;cases ok
        | some d =>
          rw [found] at ok
          exact .next found (digit_lt found) (ih ok)

theorem numeral {s v tail} (ok : integer s = some (.symbol (.number v),tail)) :
    Numeral s v tail := by
  rw [integer] at ok
  cases rad : radix s with
  | mk b ds =>
    rw [rad] at ok
    cases ds with
    | nil => cases ok
    | cons c cs =>
      dsimp only at ok
      cases lead : digit b c with
      | none => rw [lead] at ok;cases ok
      | some d =>
        rw [lead] at ok
        dsimp only [Bind.bind,Option.bind] at ok
        cases done : more b 1024 d cs with
        | none => rw [done] at ok;cases ok
        | some p =>
          obtain ⟨n,t⟩ := p
          rw [done] at ok
          cases ok
          exact ⟨b,c,cs,d,n,rad,lead,digit_lt lead,digits done,rfl⟩

theorem quoted {line c cs v rest} (ok : next line c cs = some (.symbol (.number v),rest)) :
    c = '"' ∧ Numeral cs v rest := by
  rw [next] at ok
  split at ok
  next yes => exact ⟨yes.1,numeral ok⟩
  next _ =>
    rw [ordinary] at ok
    cases used : PromiseMethod.extra line c cs with
    | none => rw [used] at ok;cases ok
    | some y =>
      obtain ⟨p,t⟩ := y
      rw [used] at ok
      dsimp only [Bind.bind,Option.bind] at ok
      split at ok <;> cases ok
      rename_i skip
      exact False.elim (skip v rfl)

/-- Carry an explicit witness for every numeric-token origin through
whitespace, comments and punctuation, all the way to end of input. -/
inductive Scanned : Bool → Raw → Tokens → Prop where
  | stop : Scanned line [] []
  | step {p : Part} : next line c cs = some (p,rest) →
      (∀ code, p = .symbol (.number code) → c = '"' ∧ Numeral cs code rest) →
      Scanned p.after rest ts → Scanned line (c::cs) (p.emit line ts)

theorem scanned {fuel line s ts} (ok : IntlLocaleCut.scan next fuel line s = some ts) :
    Scanned line s ts := by
  induction fuel generalizing line s ts with
  | zero =>
    cases s with
    | nil => cases ok;exact .stop
    | cons => cases ok
  | succ n ih =>
    cases s with
    | nil => cases ok;exact .stop
    | cons c cs =>
      rw [IntlLocaleCut.scan] at ok
      cases got : next line c cs with
      | none => rw [got] at ok;cases ok
      | some pair =>
        obtain ⟨p,rest⟩ := pair
        rw [got] at ok
        dsimp only [Bind.bind,Option.bind] at ok
        cases later : IntlLocaleCut.scan next n p.after rest with
        | none => rw [later] at ok;cases ok
        | some more =>
          rw [later] at ok
          cases ok
          exact .step got (fun code hit => quoted (hit ▸ got)) (ih later)

theorem readToEnd {body ts} (ok : lexAll body = .ok ts) :
    Scanned false (bytes body) ts := by
  rw [lexAll,IntlLocaleCut.lexAll] at ok
  split at ok
  · cases ok
  · split at ok
    next ts' h => cases ok;exact scanned h
    next => cases ok

end JsProof.Test262.IntlNumberLimits
