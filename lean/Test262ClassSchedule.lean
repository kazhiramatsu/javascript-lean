import Test262ClassScheduleError

/-!
A complete Script derivation for public field evaluation. The helper
requirement is computed from the parsed actions and is visible in Pass.
The surrounding Script mode does not change strict field evaluation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassSchedule
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)
open Objects.ClassDefinition (Field Pending Captured Filled Interrupted)
open Classes.Fields (Scalar)
open ClassStatic (blank)

/-- On the same pre-heap, a public field definition never calls an
inherited setter. Ordinary assignment would execute its throwing body. -/
theorem field_over_accessor {h u : World} {id parent setter n : ObjectId} {o : Object}
    {p : Saved} {v : V} (initial : init u id p.init = some (.normal v,h))
    (node : h.node id = some o) (absent : o.own p.name = none) (ext : o.extensible = true)
    (found : Search h id p.name n (some ⟨parent,.accessor none (some setter) false true⟩)) :
    Filled init id u [p] (h.setNode id (o.put p.name (.fresh v))) ∧
    ∃ err t, ClassOverride.poison [] setter (.object id) [v] h = (.throwValue err,t) ∧
      Objects.Set (ClassOverride.poison []) h id p.name v (.object id) n (.throwValue err,t) :=
  ⟨.cons initial (ClassDefinition.creates node absent ext) .nil,
    .object h.nodes.length,_,rfl,ClassDefinition.inherited_setter found rfl⟩

def start (b : Bool) := put SuperErrors.initial "neverExecuted" (flag b)

def initial : Machine := {heap := SuperErrors.initial}

def Program.run (_ : Bool) : Program → Option World
  | .ordinary xs => do return (← execute initial xs).heap
  | .abrupt r => r.run
  | .name b left right => do right.run (← left.run (start b))

def Program.helper : Program → Bool
  | .ordinary xs => xs.any Action.helper
  | _ => false

def Program.check (strict : Bool) (p : Program) := (p.run strict).isSome
def Program.accept (helpers : Bool) (p : Program) :=
  decide (p.helper = helpers) && (p.check false && p.check true)

def Program.both := Program.accept false
def Program.helpers := Program.accept true

def Passed (_ : Bool) : Program → World → Prop
  | .ordinary xs,t => ∃ m, Executes initial xs m ∧ m.heap = t
  | .abrupt r,t => r.Passed t
  | .name b left right,t => ∃ u, left.Passed (start b) u ∧ right.Passed u t

variable {strict helpers : Bool} {p : Program} {h : World}

theorem run_iff : p.run strict = some h ↔ Passed strict p h := by
  cases p with
  | ordinary xs =>
    constructor
    · intro ok
      obtain ⟨_,ran,done⟩ := unpack ok
      exact ⟨_,execute_iff.mp ran,Option.some.inj done⟩
    · rintro ⟨_,ran,rfl⟩
      exact repack (execute_iff.mpr ran) rfl
  | abrupt r => exact raised_iff
  | name b left right =>
    constructor
    · intro ok
      obtain ⟨_,first,second⟩ := unpack ok
      exact ⟨_,name_error_iff.mp first,name_error_iff.mp second⟩
    · rintro ⟨_,first,second⟩
      exact repack (name_error_iff.mpr first) (name_error_iff.mpr second)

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

def Pass (helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts p h, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.helper = helpers ∧ Passed strict p h

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.accept helpers = true) (mode : Bool) : Pass helpers mode (script mode src) := by
  rw [Program.accept,Bool.and_eq_true,Bool.and_eq_true] at checked
  have check : p.check mode = true := by
    cases mode with
    | false => exact checked.2.1
    | true => exact checked.2.2
  obtain ⟨h,ok⟩ := check_iff.mp check
  exact ⟨ts,p,h,lexedWith lexAll bind comment lex mode,read,of_decide_eq_true checked.1,ok⟩
end JsProof.Test262.ClassSchedule
