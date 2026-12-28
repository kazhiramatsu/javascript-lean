import Test262CompoundPrivate
import ObjectCompoundPower

/-!
A diagnostic subset of the shared private assignment reader. Verify the operator, both operands and both fixed numeric comparisons after the shared full-source parse.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PrivateExponent
open Values (Datum Number)
open Objects
open Objects.Compound.Power (Engine number ExactAt Inputs withEngine)
open Classes (Address)
open CompoundPrivate (HeapState)
open GeneratorMeta (unpack repack guarded)

abbrev Tokens := CompoundPrivate.Tokens
def lex := CompoundPrivate.lexAll

inductive Program where
  | data | capture
  deriving Repr, DecidableEq, Lean.ToExpr

def num (x : Nat) := Datum.number (Number.ofNat x)

def Program.expand (p : Program) : CompoundPrivate.Program :=
  ⟨match p with | .data => .data (num 10) | .capture => .capture (num 10),
  .binary .exp,.literal (num 3),.stored (num 1000) (num 1000)⟩

def member : CompoundPrivate.Member → Option (Program × Datum)
  | .data old => some (.data,old)
  | .capture old => some (.capture,old)
  | _ => none

def project (raw : CompoundPrivate.Program) : Option Program := do
  let (p,x) ← member raw.member
  guard (decide (x = num 10 ∧ raw.op = .binary .exp))
  let .literal y := raw.arg | none
  let .stored v w := raw.expect | none
  guard (decide (y = num 3 ∧ v = num 1000 ∧ w = num 1000))
  pure p

theorem project_iff {raw p} : project raw = some p ↔ raw = p.expand := by
  constructor
  · intro ok
    obtain ⟨m,op,arg,expected⟩ := raw
    obtain ⟨⟨q,x⟩,hit,ok⟩ := unpack ok
    obtain ⟨_,first,ok⟩ := unpack ok
    change member m = _ at hit
    have facts : x = num 10 ∧ op = .binary .exp := of_decide_eq_true (guarded first)
    cases arg with
    | forbidden => cases ok
    | literal y =>
      cases expected with
      | stored v w =>
        obtain ⟨_,second,ok⟩ := unpack ok
        have more : y = num 3 ∧ v = num 1000 ∧ w = num 1000 :=
          of_decide_eq_true (guarded second)
        cases ok
        obtain ⟨rfl,rfl,rfl⟩ := more
        obtain ⟨rfl,rfl⟩ := facts
        cases m <;> cases hit <;> rfl
      | _ => cases ok
  · intro eq
    subst raw
    cases p <;> rfl

def parse (ts : Tokens) : Option Program := CompoundPrivate.parse ts >>= project

theorem parse_iff {ts p} : parse ts = some p ↔ CompoundPrivate.parse ts = some p.expand := by
  constructor
  · intro ok
    obtain ⟨raw,source,chosen⟩ := unpack ok
    rw [project_iff.mp chosen] at source
    exact source
  · intro ok
    exact repack ok (project_iff.mpr rfl)

end JsProof.Test262.PrivateExponent
