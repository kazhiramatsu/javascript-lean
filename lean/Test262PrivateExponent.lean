import Test262PrivateExponentExecute

/-!
An independent diagnostic for fixed assertion targets in **=. The unmodified universal checker continues to refuse these two programs. No native exponentiation policy is inferred from the reference implementation.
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

/-- Change a single input pair. This does not assert that a named engine
uses either policy, or that the unspecified rest of a policy is correct. -/
def substitute (base : Engine) (v : Number) : Engine := fun x y =>
  if x = .ofNat 10 ∧ y = .ofNat 3 then v else base x y

def adjacent : Number := .ofBits 0x408f400000000001

theorem adjacent_bits :
    (Number.ofNat 1000).bits = 0x408f400000000000 ∧
    adjacent.bits = 0x408f400000000001 ∧ adjacent ≠ Number.ofNat 1000 := by
  decide +kernel

theorem unchanged (base : Engine) (v x y : Number)
    (other : ¬(x = .ofNat 10 ∧ y = .ofNat 3)) :
    substitute base v x y = base x y := ite_eq_right other

theorem exact_policy (p : Program) (base : Engine) :
    Accepted p (substitute base (.ofNat 1000)) :=
  (accepted_iff ..).mpr rfl

theorem other_policy (p : Program) (base : Engine) :
    ¬Accepted p (substitute base adjacent) :=
  fun ok => adjacent_bits.2.2 ((accepted_iff ..).mp ok)

theorem not_known (h : HeapState) (a : Address) :
    CompoundPrivate.operation h a (number 10) (num 3) (.binary .exp) = some .arbitrary := rfl

theorem not_unconditional (p : Program) : p.expand.check = false := by
  cases ok : p.expand.check with
  | false => rfl
  | true =>
    obtain ⟨_,accepted⟩ := CompoundPrivate.check_iff.mp ok
    obtain ⟨_,known,_⟩ := CompoundPrivate.Passed.written
      (arg := num 3) (old := num 10) (expected := num 1000) (savedValue := num 1000)
      accepted rfl rfl (installed p) (read p) rfl
    have impossible := (not_known (heap p) (address p)).symm.trans known
    cases impossible

def check (p : Program) : Bool :=
  let answer := CompoundPrivate.Program.verify (address p)
    (.normal (number 1000),after p (.ofNat 1000)) p.expand
  answer.isSome

theorem checked (p : Program) : check p = true := by cases p <;> rfl

structure Findings (p : Program) : Prop where
  exampleChecked : check p = true
  installed : p.expand.Installed (address p) (heap p)
  refused : p.expand.check = false
  represented : Inputs 10 3
  conditional : ∀ e, Accepted p e ↔ ExactAt e 10 3
  result : ∀ e, Executes p e (.normal (.primitive (.number (operand e))),after p (operand e))
  field : ∀ e, Classes.findSlot (after p (operand e)) (sink p) =
    some (.field (.number (operand e)))
  observed : ∀ e, CompoundPrivate.savedField (after p (operand e)) (address p) p.expand.member =
    some (.normal (.primitive (.number (operand e))),after p (operand e))
  control : ∀ base, Accepted p (substitute base (.ofNat 1000)) ∧
    ¬Accepted p (substitute base adjacent)

theorem findings (p : Program) (ok : check p = true) : Findings p :=
  ⟨ok,installed p,not_unconditional p,representable,accepted_iff p,executes p,
   fun e => stored p (operand e),fun e => readback p (operand e),
   fun base => ⟨exact_policy p base,other_policy p base⟩⟩

def Diagnostic (caller : Bool) (src : String) :=
  ∃ ts, ∃ p : Program, LexedWith lex caller src ts ∧ CompoundPrivate.parse ts = some p.expand ∧ Findings p

theorem diagnostic_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Diagnostic strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parse_iff.mp parsed,findings p ok⟩

theorem replay {caller src} (ok : Diagnostic caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,proof⟩ := ok
  exact ⟨ts,p,tokens,parse_iff.mpr parsed,proof.exampleChecked⟩

theorem Diagnostic.requires_exactness {caller src} (ok : Diagnostic caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧
      (∀ e, Accepted p e ↔ ExactAt e 10 3) ∧ ¬∀ e, Accepted p e := by
  obtain ⟨ts,p,tokens,parsed,proof⟩ := ok
  exact ⟨ts,p,tokens,parse_iff.mpr parsed,proof.conditional,
    fun every => (proof.control (fun x _ => x)).2 (every _)⟩

end JsProof.Test262.PrivateExponent
