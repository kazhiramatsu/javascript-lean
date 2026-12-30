import Test262TemporalDurationReuseProgram

/-!
Extend the decimal lexer at numeric token boundaries for exact nonnegative integral powers of ten.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationReuse
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalRelations (Bound Declare Initialized Pending)
open TopLevel (Env)
open TemporalFieldCopy (Bag Stored Collected Changed Receiver Home build order realm site change)

abbrev Tokens := TemporalLex.Tokens

def decimals (n : Nat) : List Char → Nat × List Char
  | [] => (n,[])
  | c::cs => if digit c then decimals (n*10+(c.toNat-48)) cs else (n,c::cs)

/-- Nonnegative exponent only. Do not approximate syntactically larger
numbers, negative powers, or words glued to a preceding literal. -/
def exponent (c : Char) (cs : List Char) : Option (Nat × List Char) := do
  guard (digit c && (c != '0' || !cs.head?.any digit))
  let (m,t) := decimals (c.toNat-48) cs
  let h::t := t | none
  guard (h == 'e' || h == 'E')
  let t := match t with | '+'::t => t | _ => t
  guard (t.head?.any digit)
  let (power,tail) := decimals 0 t
  guard (power ≤ 15 && !tail.head?.any idPart)
  let n := m * 10^power
  guard (n ≤ 9007199254740991)
  return (n,tail)

theorem exactExponent {c cs n t} (hit : exponent c cs = some (n,t)) :
    ∃ m k, k ≤ 15 ∧ n = m * 10^k ∧ n ≤ 9007199254740991 := by
  unfold exponent at hit
  obtain ⟨_,_,hit⟩ := Exact.next hit
  split at hit
  split at hit
  · obtain ⟨_,_,hit⟩ := Exact.next hit
    obtain ⟨_,_,hit⟩ := Exact.next hit
    split at hit
    obtain ⟨_,e,hit⟩ := Exact.next hit
    obtain ⟨_,v,hit⟩ := Exact.next hit
    cases hit
    exact ⟨_,_,of_decide_eq_true (Bool.and_eq_true_iff.mp (TemporalFast.enabled e)).1,
      rfl,TemporalFast.enabled v⟩
  · cases hit

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,c::cs => do
    if let some (n,t) := exponent c cs then
      return ⟨.js (.number n),line⟩ :: (← scan fuel false t)
    let (p,t) ← Runtime.Lex.read false line c cs
    match p with
    | .space next => scan fuel next t
    | .symbol k => return ⟨.js k,line⟩ :: (← scan fuel false t)

def lexAll (s : String) : Result Tokens :=
  match scan (s.utf8ByteSize + 1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported fields or constructor token"

end JsProof.Test262.TemporalDurationReuse
