import Test262KeyedEachCommands

/-!
Modes are executed separately against freshly created stores. The
two-mode certificate requires both complete executions. A mode-specific
certificate says nothing about execution under the other mode.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedEach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open KeyedTable (Brand Binding Leaf)
open Keyed (Entry)

def execute (strict : Bool) (s : State) : List Command → Option State
  | [] => some s
  | cmd::xs => do execute strict (← run strict s cmd) xs

inductive Steps (strict : Bool) : State → List Command → State → Prop
  | nil : Steps strict s [] s
  | next : Step strict s t cmd → Steps strict t xs z → Steps strict s (cmd::xs) z

def Program.run (p : Program) (strict : Bool) : Option State := execute strict {} p.body
def Program.accept (p : Program) (strict : Bool) : Bool := (p.run strict).isSome
def Program.sloppy (p : Program) := p.accept false
def Program.strictOnly (p : Program) := p.accept true
def Program.both (p : Program) := p.sloppy && p.strictOnly

def Passed (strict : Bool) (p : Program) (z : State) := Steps strict {} p.body z

variable {strict : Bool} {s z : State} {xs : List Command} {p : Program}

theorem steps_iff : execute strict s xs = some z ↔ Steps strict s xs z := by
  constructor
  · intro ok
    induction xs generalizing s with
    | nil => cases ok;exact .nil
    | cons _ _ ih =>
      obtain ⟨_,first,more⟩ := unpack ok
      exact .next (step_iff.mp first) (ih more)
  · intro ok
    induction ok with
    | nil => rfl
    | next first _ more => exact repack (step_iff.mpr first) more

theorem run_iff : p.run strict = some z ↔ Passed strict p z := steps_iff

theorem Passed.unique (a : Passed strict p s) (b : Passed strict p z) : s = z :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

theorem accepted_iff : p.accept strict = true ↔ ∃ z, Passed strict p z := by
  unfold Program.accept
  constructor
  · intro ok
    cases hit : p.run strict with
    | none => rw [hit] at ok;cases ok
    | some z => exact ⟨_,run_iff.mp hit⟩
  · rintro ⟨_,proof⟩;rw [run_iff.mpr proof];rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p z, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed strict p z

variable {src header body : String} {ts : Tokens}

theorem passMode (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p) (checked : p.accept strict = true) :
    Pass strict (script strict src) := by
  obtain ⟨z,proof⟩ := accepted_iff.mp checked
  exact ⟨ts,p,z,lexedWith lexAll bind comment lex strict,read,proof⟩

theorem passSloppy (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p) (checked : p.sloppy = true) :
    Pass false (script false src) := passMode bind comment lex read checked

theorem passStrict (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p) (checked : p.strictOnly = true) :
    Pass true (script true src) := passMode bind comment lex read checked

theorem passBoth (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) := by
  obtain ⟨sloppy,strict⟩ := Bool.and_eq_true_iff.mp checked
  cases mode
  · exact passSloppy bind comment lex read sloppy
  · exact passStrict bind comment lex read strict
end JsProof.Test262.KeyedEach
