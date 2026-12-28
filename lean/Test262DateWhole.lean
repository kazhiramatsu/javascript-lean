import Test262DateExpr

/-!
Read a decimal coefficient and exponent as a single token. The permitted
scale must cancel all fractional places and the resulting mathematical
integer must lie in the consecutive integer range of binary64.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateWhole
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

abbrev Tokens := TemporalLex.Tokens
open GeneratorMeta (unpack guarded)

def digits (a places : Nat) : List Char → Nat × Nat × List Char
  | [] => (a,places,[])
  | c::cs => if digit c then digits (10*a + (c.toNat - 48)) (places+1) cs
    else (a,places,c::cs)

def scale (a shift places : Nat) : Option Nat := do
  guard (decide (places ≤ shift ∧ shift ≤ 20))
  let n := a * 10^(shift-places)
  guard (decide (n ≤ 9007199254740991))
  return n

theorem scaled {a shift places n} (ok : scale a shift places = some n) :
    n * 10^places = a * 10^shift ∧ n ≤ 9007199254740991 := by
  rw [scale] at ok
  obtain ⟨_,valid,ok⟩ := unpack ok
  obtain ⟨_,safe,ok⟩ := unpack ok
  have le := (show places ≤ shift ∧ shift ≤ 20 from of_decide_eq_true (guarded valid)).1
  cases ok
  refine ⟨?_,of_decide_eq_true (guarded safe)⟩
  rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel le]

def integral (c : Char) (cs : List Char) : Option (Nat × List Char) := do
  guard (digit c && (c != '0' || !cs.head?.any digit))
  let (a,_,rest) := digits (c.toNat - 48) 1 cs
  let (coeff,places,t) := match rest with
    | '.'::tail => digits a 0 tail
    | _ => (a,0,rest)
  let (shift,tail) ← match t with
    | 'e'::xs | 'E'::xs => do
      let xs := match xs with | '+'::ys => ys | _ => xs
      let (n,len,ys) := digits 0 0 xs
      guard (len > 0)
      pure (n,ys)
    | _ => pure (0,t)
  guard (!tail.head?.any (fun d => idPart d || d == '.' || d == '\\' || d.toNat ≥ 128))
  return (← scale coeff shift places,tail)

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,c::cs => do
    if digit c then
      let (n,t) ← integral c cs
      return ⟨.js (.number n),line⟩ :: (← scan fuel false t)
    let (p,t) ← Runtime.Lex.read false line c cs
    match p with
    | .space next => scan fuel next t
    | .symbol k => return ⟨.js k,line⟩ :: (← scan fuel false t)

def lexAll (s : String) : Result Tokens :=
  match scan (s.utf8ByteSize + 1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported integral Date expression"

end JsProof.Test262.DateWhole
