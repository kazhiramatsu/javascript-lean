import Test262LexicalForArray
import Test262LabelBreakStep
import Test262PropertyHelper

/-!
Assertions evaluate the requested index expression, read one actual own slot, call its captured function in the final store and check SameValue. All non-negative sums must be exact in binary64.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalFor
open ForOf.Lexical (num Answer)
open Values (Number)

inductive Expect where
  | index
  | literal (n : Nat)
  | offset (n : Nat)
  deriving Lean.ToExpr

def Expect.value (e : Expect) (k : Nat) :=
  match e with
  | .index => k
  | .literal n => n
  | .offset n => k+n

theorem added {k n : Nat} (ok : k+n ≤ 2^53) :
    (Number.ofNat ((Expect.offset n).value k)).finiteUnits =
      some (false,k*2^1074 + n*2^1074) :=
  (LabelBreak.add_units ok).2.2

theorem compared {i limit : Nat} (atMost : i ≤ limit) (exact : limit ≤ 2^53) :
    (Number.ofNat i).lt (Number.ofNat limit) = decide (i < limit) :=
  Number.natural_lt (Nat.le_trans atMost exact) exact

structure Program where
  phase : Phase
  n : Nat
  first : Expect
  second : Option (Nat × Expect)
  deriving Lean.ToExpr

def Program.other (p : Program) : Option Nat := p.second.map Prod.fst
def Program.primary (p : Program) := series p.phase p.n 0
def Program.secondary (p : Program) (offset : Nat) := series p.phase p.n offset

def valid (p : Program) :=
  decide (size p.phase p.n ≤ Objects.Arrays.maxLength) &&
  (decide (p.other.getD 0 + p.n ≤ 2^53) && decide (p.first.value p.n ≤ 2^53) &&
   decide ((p.second.getD (0,.index)).2.value p.n ≤ 2^53))

def accepts (v : Objects.Value) (a : Option Answer) : Bool :=
  match a with
  | some (.normal w) => Properties.same v w
  | _ => false

theorem accepts_iff {v a} :
    accepts v a = true ↔ a = some (.normal v) := by
  cases a with
  | none => exact ⟨nofun,nofun⟩
  | some a =>
    cases a with
    | normal w =>
      rw [accepts,Properties.same_iff]
      exact ⟨fun eq => (by cases eq; rfl),fun eq => (by cases eq; rfl)⟩
    | _ => exact ⟨nofun,nofun⟩

def verify (s : Local) (e : Expect) (k : Nat) : Bool :=
  decide (e.value k ≤ 2^53) &&
  match pick s.saved k with
  | some ref => accepts (num (e.value k)) (invoke s.current ref).2
  | none => false

def Probe (right : Bool) (s : Local) (e : Expect) (k : Nat) :=
  e.value k ≤ 2^53 ∧ ∃ ref,
    pick s.saved k = some ref ∧
    ForOf.Sparse.Read (array right s.saved) k
      (.normal (reference right ref),ForOf.Sparse.realm (array right s.saved)) ∧
    ref.fn.invoke s.current.cell.memory = some (.normal (num (e.value k)))

theorem verify_iff {s e k} (right : Bool)
    (fits : s.saved.length ≤ Objects.Arrays.maxLength) :
    verify s e k = true ↔ Probe right s e k := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨bound,ok⟩ := h
    cases hit : pick s.saved k with
    | none => rw [hit] at ok; cases ok
    | some ref =>
      rw [hit] at ok
      exact ⟨bound,ref,hit,indexed fits hit right,accepts_iff.mp ok⟩
  · rintro ⟨bound,ref,hit,_,call⟩
    rw [hit]
    exact ⟨bound,accepts_iff.mpr call⟩

def pass (p : Program) (k : Nat) :=
  verify p.primary p.first k &&
  match p.second with
  | some (offset,e) => verify (p.secondary offset) e k
  | none => true

def Checked (p : Program) (k : Nat) :=
  Probe false p.primary p.first k ∧
  ∀ offset e, p.second = some (offset,e) → Probe true (p.secondary offset) e k

theorem pass_iff {p k} (ok : valid p = true) :
    pass p k = true ↔ Checked p k := by
  have fits : size p.phase p.n ≤ Objects.Arrays.maxLength := by
    rw [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ok.1
  have bound (offset : Nat) : (series p.phase p.n offset).saved.length ≤ Objects.Arrays.maxLength := by
    rw [length]; exact fits
  rw [pass,Checked,Program.primary,Bool.and_eq_true,verify_iff false (bound 0)]
  cases opt : p.second with
  | none => exact ⟨fun h => ⟨h.1,fun _ _ => nofun⟩, fun h => ⟨h.1,rfl⟩⟩
  | some pair =>
    obtain ⟨offset,e⟩ := pair
    constructor
    · intro h
      refine ⟨h.1,?_⟩
      intro j f eq
      cases eq
      exact (verify_iff true (bound _)).mp h.2
    · intro h
      exact ⟨h.1,(verify_iff true (bound _)).mpr (h.2 offset e rfl)⟩

end JsProof.Test262.LexicalFor
