import NumberPrecision
import ObjectIntlLunarFieldsSearch

/-!
Unsigned ASCII decimal labels, with or without leading zeroes. The
parser consumes digits in left-to-right order. parseInt stops at the
non-numeric suffix, whereas unary plus requires the complete word.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LunarCompare
open Values (Text Number)

def scan : Text → Nat → Nat × Text
  | [], n => (n,[])
  | c::cs,n => if 48 ≤ c ∧ c ≤ 57 then scan cs (10*n+(c-48)) else (n,c::cs)

def decimal (s : Text) : Option Nat :=
  if s.isEmpty then none else
  let p := scan s 0
  if p.2.isEmpty then some p.1 else none

inductive Label : Nat → Text → Prop
  | first (small : d < 10) : Label d [48+d]
  | more (old : Label n xs) (small : d < 10) : Label (10*n+d) (xs ++ [48+d])

theorem step (n d : Nat) (small : d < 10) (xs : Text) :
    scan ((48+d) :: xs) n = scan xs (10*n+d) := by
  have hi : 48+d ≤ 57 := Nat.add_le_add_left (show d ≤ 9 from Nat.le_of_lt_succ small) 48
  rw [scan,ite_eq_left (And.intro (Nat.le_add_right 48 d) hi),Nat.add_sub_cancel_left]

theorem scanned {n xs} (h : Label n xs) (ys) : scan (xs ++ ys) 0 = scan ys n := by
  induction h generalizing ys with
  | first small => rw [List.cons_append, List.nil_append, step _ _ small, Nat.mul_zero, Nat.zero_add]
  | more _ small ih => rw [List.append_assoc,ih,List.cons_append,List.nil_append,step _ _ small]

theorem nonempty {n xs} (h : Label n xs) : xs.isEmpty = false := by
  cases h with
  | first => rfl
  | @more n ys d h _ => cases ys <;> rfl

theorem decoded {n xs} (h : Label n xs) : decimal xs = some n := by
  have ok := scanned h []
  rw [List.append_nil] at ok
  rw [decimal,nonempty h,ok]
  rfl

structure Exact (text : Text) (n : Nat) : Prop where
  numeric : decimal text = some n
  integer : (Number.ofNat n).finiteUnits = some (false,n*2^1074)

structure Digits (n : Nat) (xs : Text) : Prop where
  label : Label n xs
  legal : n ≤ 2^53

theorem exactValue {n xs} (digits : Digits n xs) : Exact xs n :=
  ⟨decoded digits.label,Number.natural_exact digits.legal⟩

def bis : Text := [98,105,115]

theorem bisSuffix {n xs} (h : Digits n xs) :
    decimal (xs ++ bis) = none ∧ scan (xs ++ bis) 0 = (n,bis) ∧
    (Number.ofNat n).finiteUnits = some (false,n*2^1074) := by
  have r : scan (xs ++ bis) 0 = (n,bis) := scanned h.label bis
  refine ⟨?_,r,(exactValue h).integer⟩
  unfold decimal
  rw [r]
  cases xs <;> rfl

end JsProof.Objects.Intl.LunarCompare
