import Test262ClassStaticValue

/-!
Static class declarations and all following observations, in order.
Order checks require the compareArray harness. Standalone checks do not
use that include. The harness choice is part of the final theorem.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassStatic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Properties (Fields Applies)

def Group.run (g : Group) (h : World) : Option World := do
  let (cls,t) ← blank (register h g.before) g.className
  let w ← install cls.ctor {heap := t} g.elements
  let z := register (put w.heap g.className (.object cls.ctor)) g.after
  observe {w with heap := z} cls.ctor g.query

def Group.Passed (g : Group) (h u : World) : Prop :=
  ∃ cls t w, blank (register h g.before) g.className = some (cls,t) ∧
    Installed cls.ctor {heap := t} g.elements w ∧
    let z := register (put w.heap g.className (.object cls.ctor)) g.after
    Observed {w with heap := z} cls.ctor g.query u

theorem group_iff {g : Group} {h u : World} : g.run h = some u ↔ g.Passed h u := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,built,ok⟩ := unpack ok
    obtain ⟨_,installed,read⟩ := unpack ok
    exact ⟨_,_,_,built,install_iff.mp installed,observe_iff.mp read⟩
  · rintro ⟨_,_,_,built,installed,read⟩
    exact repack built (repack (install_iff.mpr installed) (observe_iff.mpr read))

def groups (h : World) : List Group → Option World
  | [] => some h
  | g::rest => do groups (← g.run h) rest

inductive Groups : World → List Group → World → Prop where
  | done : Groups h [] h
  | add {g : Group} : g.Passed h t → Groups t rest w → Groups h (g::rest) w

theorem groups_iff {gs : List Group} {h t : World} : groups h gs = some t ↔ Groups h gs t := by
  induction gs generalizing h with
  | nil =>
    constructor
    · intro ok;cases ok;exact .done
    · intro ok;cases ok;rfl
  | cons g gs ih =>
    constructor
    · intro ok
      obtain ⟨_,first,rest⟩ := unpack ok
      exact .add (group_iff.mp first) (ih.mp rest)
    · intro ok
      cases ok with | add first rest => exact repack (group_iff.mpr first) (ih.mpr rest)

def Program.run (_ : Bool) : Program → Option World
  | .locked variableName checks => ClassStatic.locked (initial variableName) checks
  | .series _ checks => groups SuperErrors.initial checks

def Program.ordered : Program → Bool
  | .locked .. => false
  | .series ordered _ => ordered

def Program.check (strict : Bool) (p : Program) := (p.run strict).isSome
def Program.accept (arrays : Bool) (p : Program) :=
  decide (p.ordered = arrays) && (p.check false && p.check true)

def Program.both := Program.accept false
def Program.arrays := Program.accept true

def Passed (_ : Bool) : Program → World → Prop
  | .locked variableName checks,h => Locked (initial variableName) checks h
  | .series _ checks,h => Groups SuperErrors.initial checks h

variable {strict arrays : Bool} {p : Program} {h : World}

theorem run_iff : p.run strict = some h ↔ Passed strict p h := by
  cases p with
  | locked _ _ => exact locked_iff
  | series _ _ => exact groups_iff

theorem check_iff : p.check strict = true ↔ ∃ last, Passed strict p last := by
  rw [Program.check]
  constructor
  · intro ok
    cases hit : p.run strict with
    | none => rw [hit] at ok; cases ok
    | some last => exact ⟨_,run_iff.mp hit⟩
  · rintro ⟨last,proof⟩
    rw [run_iff.mpr proof]; rfl

theorem Passed.unique {u : World} (a : Passed strict p h) (b : Passed strict p u) :
    h = u := Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

def Pass (arrays strict : Bool) (effective : String) : Prop :=
  ∃ ts p h, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.ordered = arrays ∧ Passed strict p h

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.accept arrays = true) (mode : Bool) : Pass arrays mode (script mode src) := by
  rw [Program.accept,Bool.and_eq_true,Bool.and_eq_true] at checked
  have check : p.check mode = true := by
    cases mode with
    | false => exact checked.2.1
    | true => exact checked.2.2
  obtain ⟨h,ok⟩ := check_iff.mp check
  exact ⟨ts,p,h,lexedWith lexAll bind comment lex mode,read,of_decide_eq_true checked.1,ok⟩
end JsProof.Test262.ClassStatic
