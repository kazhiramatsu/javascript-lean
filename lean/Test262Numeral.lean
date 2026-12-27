import Test262NumeralCompare
import Test262RuntimeEnv

/-!
Nonempty Scripts made of checked equality observations and closed
assert.throws calls. A missing binding on the left throws before the
right operand of a binary expression can be evaluated. That operand
must still be legal in the current mode.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Numeral
open Values

def validRight (strict : Bool) : Sign → Option Term → Bool
  | .none,none => true
  | .plus,some t | .minus,some t => (value strict t.raw).isSome
  | _,_ => false

def LegalRight (strict : Bool) : Sign → Option Term → Prop
  | .none,none => True
  | .plus,some t | .minus,some t => ∃ m, Denotes strict t.raw m
  | _,_ => False

theorem admissible {strict s} :
    (value strict s).isSome = true ↔ ∃ x, Denotes strict s x := by
  constructor
  · intro ok
    cases h : value strict s with
    | none => rw [h] at ok; cases ok
    | some x => exact ⟨x,value_iff.mp h⟩
  · rintro ⟨x,h⟩
    rw [value_iff.mpr h]
    rfl

theorem right_iff {strict op arg} :
    validRight strict op arg = true ↔ LegalRight strict op arg := by
  cases op <;> cases arg <;> simp only [validRight,LegalRight,admissible,
    Bool.false_eq_true, eq_self]

theorem LegalRight.sloppy {op arg} (h : LegalRight true op arg) : LegalRight false op arg := by
  cases op <;> cases arg <;> simp only [LegalRight] at h ⊢
  all_goals first | exact h | (obtain ⟨v,hv⟩ := h; exact ⟨v,strict_implies_sloppy hv⟩)

/-- The continuation includes all right-operand effects and coercions.
The result also holds for an arbitrary surrounding state that lacks x. -/
def FailedLookup (name : String) : Prop :=
  Realm.scriptNames.contains name = false ∧
  ∀ (s : Runtime.State), Runtime.resolve s name = .unresolvable →
    ∀ k : Runtime.Datum → Except Runtime.Error Runtime.Outcome,
      (Runtime.get s name >>= k) = .error .reference

theorem missing {name : String} (fresh : Realm.scriptNames.contains name = false) :
    FailedLookup name := by
  refine ⟨fresh,?_⟩
  intro s h k
  rw [Runtime.get,h]
  rfl

def Statement.check (strict : Bool) : Statement → Bool
  | .compare kind lhs rhs => Numeral.compare strict kind lhs rhs
  | .unbound x op arg => !Realm.scriptNames.contains x && validRight strict op arg

def Completed (strict : Bool) : Statement → Prop
  | .compare kind lhs rhs => Compared strict kind lhs rhs
  | .unbound x op arg => FailedLookup x ∧ LegalRight strict op arg

variable {strict : Bool} {a : Statement} {p : Program}

theorem completed_iff : a.check strict = true ↔ Completed strict a := by
  cases a with
  | compare => exact compare_iff
  | unbound x op arg =>
    rw [Statement.check,Completed,Bool.and_eq_true,Bool.not_eq_true',right_iff]
    exact ⟨fun h => ⟨missing h.1,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩

theorem Completed.sloppy (h : Completed true a) : Completed false a := by
  cases a with
  | compare => exact Compared.sloppy h
  | unbound => exact ⟨h.1,h.2.sloppy⟩

def check (strict : Bool) : Program → Bool
  | [] => true
  | a :: rest => a.check strict && check strict rest

inductive Runs (strict : Bool) : Program → Prop where
  | done : Runs strict []
  | next {s rest} (first : Completed strict s) (more : Runs strict rest) :
      Runs strict (s :: rest)

theorem Runs.checked (h : Runs strict p) : check strict p = true := by
  induction h with
  | done => rfl
  | next first _ ih =>
    rw [check,completed_iff.mpr first,ih]
    rfl

theorem run_iff : check strict p = true ↔ Runs strict p := by
  refine ⟨?_,Runs.checked⟩
  induction p with
  | nil => exact fun _ => .done
  | cons s ss ih =>
    rw [check,Bool.and_eq_true,completed_iff]
    exact fun h => .next h.1 (ih h.2)

theorem Runs.sloppy (h : Runs true p) : Runs false p := by
  induction h with
  | done => exact .done
  | next first _ ih => exact .next first.sloppy ih

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ header body ts p, effective = script strict (header ++ body) ∧
    headerOK header = true ∧ Scanner.Scanned false (bytes body) ts ∧
    parse ts = some p ∧ Runs strict p

variable {src header body : String} {ts : Tokens}

theorem pass (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (h : check strict p = true) : Pass strict (script strict src) :=
  ⟨header,body,ts,p,congrArg (script strict) bind,comment,lexed_body lex,read,run_iff.mp h⟩

theorem both (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (h : check true p = true) (mode : Bool) : Pass mode (script mode src) := by
  cases mode with
  | false => exact pass bind comment lex read (run_iff.mp h).sloppy.checked
  | true => exact pass bind comment lex read h

end JsProof.Test262.Numeral
