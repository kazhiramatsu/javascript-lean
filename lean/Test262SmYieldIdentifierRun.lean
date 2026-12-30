import Test262SmYieldIdentifierRead
import Test262CompoundNumbers

/-!
Keep both division results even though the assert statement overwrites the previous expression completion. The second division and the assertion use the heap from the intervening assignment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmYieldIdentifier
open Values (Number Text Datum)
open GeneratorMeta (V num flag unpack repack)
open TryCatch (World fetch write global)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken numberToken booleanToken)


def name := "yieldParsedAsIdentifier"

-- State at completion of the four var statements. Distinct writable
-- own bindings use the Script attributes (non-configurable).
def initial (p : Program) : World :=
  TryCatch.realm [global "BUGNUMBER" (num p.id),
    global "summary" (.primitive (.text (p.first ++ p.second))),
    global "yield" (num p.left),global "a" (num p.a),
    global "b" (num p.b),global "g" (num p.g),global name (flag p.initial)] [] {}

def numeric (h : World) (x : String) : Option Number := do
  let .primitive (.number n) ← fetch false x h | none
  pure n

theorem numeric_iff {h x n} :
    numeric h x = some n ↔ fetch false x h = some (.primitive (.number n)) := by
  unfold numeric
  constructor
  · intro ok
    obtain ⟨v,old,ok⟩ := unpack ok
    cases v with
    | primitive a => cases a <;> cases ok; exact old
    | _ => cases ok
  · intro ok; exact repack ok rfl

def divide (h : World) (x y : String) : Option Number := do
  let a ← numeric h x
  let b ← numeric h y
  Compound.ArithmeticNumber.run a b .div

def Division (h : World) (x y : String) (v : Number) :=
  ∃ a b, fetch false x h = some (.primitive (.number a)) ∧
    fetch false y h = some (.primitive (.number b)) ∧
    Compound.ArithmeticNumber.run a b .div = some v

theorem divided {h x y v} : divide h x y = some v ↔ Division h x y v := by
  unfold divide
  constructor
  · intro ok
    obtain ⟨a,read,ok⟩ := unpack ok
    obtain ⟨b,read',ok⟩ := unpack ok
    exact ⟨a,b,numeric_iff.mp read,numeric_iff.mp read',ok⟩
  · rintro ⟨a,b,left,right,ok⟩
    exact repack (numeric_iff.mpr left) (repack (numeric_iff.mpr right) ok)

theorem rounded {h x y v a b i j} (ok : Division h x y v)
    (lhs : fetch false x h = some (.primitive (.number a)))
    (rhs : fetch false y h = some (.primitive (.number b)))
    (na : NumberOps.numerator (.number a) = some i)
    (nb : NumberOps.numerator (.number b) = some j) (nz : b.isZero = false) :
    Decimal.Rounded (ObjectBox.sign a != ObjectBox.sign b) i.natAbs j.natAbs v := by
  obtain ⟨c,d,r,s,out⟩ := ok
  rw [lhs] at r
  rw [rhs] at s
  cases r
  cases s
  exact Compound.ArithmeticNumber.division_rounded na nb nz out

structure Trace where
  left : Number
  updated : World
  right : Number

def run (p : Program) : Option Trace := do
  let l ← divide (initial p) "yield" "a"
  let h ← write false name (flag p.assigned) (initial p)
  let r ← divide h "b" "g"
  let observed ← fetch false name h
  guard (observed = flag p.expected)
  pure ⟨l,h,r⟩

def Executes (p : Program) (t : Trace) :=
  Division (initial p) "yield" "a" t.left ∧
  write false name (flag p.assigned) (initial p) = some t.updated ∧
  Division t.updated "b" "g" t.right ∧
  fetch false name t.updated = some (flag p.expected)

theorem run_iff {p : Program} {t : Trace} : run p = some t ↔ Executes p t := by
  unfold run
  constructor
  · intro ok
    obtain ⟨l,lhs,ok⟩ := unpack ok
    obtain ⟨h,changed,ok⟩ := unpack ok
    obtain ⟨r,rhs,ok⟩ := unpack ok
    obtain ⟨v,seen,ok⟩ := unpack ok
    obtain ⟨_,yes,done⟩ := unpack ok
    by_cases e : v = flag p.expected
    · cases done; subst v; exact ⟨divided.mp lhs,changed,divided.mp rhs,seen⟩
    · rw [guard,ite_eq_right e] at yes; cases yes
  · rintro ⟨lhs,changed,rhs,ok⟩
    refine repack (divided.mpr lhs) (repack changed (repack (divided.mpr rhs) (repack ok ?_)))
    change (guard (flag p.expected = flag p.expected) >>= fun _ => some _) = _
    rw [guard,ite_eq_left rfl]
    rfl

theorem deterministic {p a b} (ha : Executes p a) (hb : Executes p b) : a = b :=
  Option.some.inj ((run_iff.mpr ha).symm.trans (run_iff.mpr hb))

end JsProof.Test262.SmYieldIdentifier
