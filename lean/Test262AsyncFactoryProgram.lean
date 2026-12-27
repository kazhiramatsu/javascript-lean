import Test262AsyncFactoryCommands
import Test262AsyncFactoryForeign

/-!
The ordinary, property-helper, dynamic, well-known intrinsics and
foreign-realm clients have separate policies. There is no dynamic
fallback for an unsupported constructor or a missing helper.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncFactory
open GeneratorMeta (World V Helpers unpack)
open AsyncConstruct.Foreign (Sample)

inductive Policy where
  | plain | property | dynamic | intrinsic | realm
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Program where
  | commands (ops : List Instruction)
  | missing
  | intrinsic
  | realm (tests : List Sample)
  deriving Repr, Lean.ToExpr

def policy : Program → Option Policy
  | .missing => some .plain
  | .intrinsic => some .intrinsic
  | .realm _ => some .realm
  | .commands ops =>
    if ops.any Instruction.property then
      if ops.any Instruction.dynamic then none else some .property
    else if ops.any Instruction.dynamic then some .dynamic else some .plain

def helpers (ops : List Instruction) : Helpers :=
  if ops.any Instruction.property then .property else .plain

def lookup : Option (Nat × World) := do
  let h ← literal (initial .ctor) ""
  let (true,t) ← helper h | none
  create t .construct []

inductive NameResult where
  | value (x : V)
  | referenceError
  deriving Repr, DecidableEq

/-- This is GetValue on a plain identifier, not typeof. An unmodeled
    global binding is outside this operation's domain. -/
def getValue (h : World) (name : String) : Option NameResult :=
  match h.read name with
  | some x => some (.value x)
  | none => if Realm.scriptNames.contains name then none else some .referenceError

theorem reference_iff (h : World) (name : String) :
    unbound h name = true ↔ getValue h name = some .referenceError := by
  unfold unbound getValue
  cases h.read name with
  | some _ => constructor <;> intro ok <;> cases ok
  | none => cases Realm.scriptNames.contains name <;> decide

def evaluate : Program → Bool
  | .commands ops => ops.any Instruction.observes &&
      (execute (initial (helpers ops)) ops).isSome
  | .missing => unbound (initial .plain) "AsyncFunction"
  | .intrinsic => lookup.isSome
  | .realm tests => !tests.isEmpty &&
      (Foreign.run Foreign.fresh tests).any (fun result =>
        decide (result.2 = tests.map Foreign.expected))

def Success : Program → Prop
  | .commands ops => ops.any Instruction.observes = true ∧
      ∃ es t, Ran (initial (helpers ops)) ops (es,t) ∧
        es.length = (ops.filter Instruction.observes).length
  | .missing => (initial .plain).read "AsyncFunction" = none ∧
      Realm.scriptNames.contains "AsyncFunction" = false ∧
      getValue (initial .plain) "AsyncFunction" = some .referenceError
  | .intrinsic =>
      ∃ h t id u, literal (initial .ctor) "" = some h ∧ helper h = some (true,t) ∧
        create t .construct [] = some (id,u) ∧ u.parent id = some (.object base) ∧
        u.has id (GeneratorMeta.key "prototype") = some false ∧ (u.role id).constructible = false
  | .realm tests => tests ≠ [] ∧ ∃ t,
      Foreign.Runs Foreign.fresh tests t (tests.map Foreign.expected) ∧
      (tests.map Foreign.expected).length = tests.length

theorem evaluate_iff (p : Program) : evaluate p = true ↔ Success p := by
  cases p with
  | missing => exact ⟨fun ok => ⟨rfl,rfl,(reference_iff ..).mp ok⟩,fun h => (reference_iff ..).mpr h.2.2⟩
  | intrinsic => exact ⟨fun _ => new_target,fun _ => rfl⟩
  | commands ops =>
    rw [evaluate,Success,Bool.and_eq_true]
    constructor
    · rintro ⟨observes,ok⟩
      cases r : execute (initial (helpers ops)) ops with
      | none => rw [r] at ok; cases ok
      | some out =>
        obtain ⟨events,t⟩ := out
        have ran := execute_iff.mp r
        exact ⟨observes,events,t,ran,ran.count⟩
    · rintro ⟨seen,es,t,h,_⟩
      rw [execute_iff.mpr h]
      exact ⟨seen,rfl⟩
  | realm tests =>
    rw [evaluate,Success,Bool.and_eq_true]
    constructor
    · rintro ⟨nonempty,ok⟩
      cases h : Foreign.run Foreign.fresh tests with
      | none => rw [h] at ok; cases ok
      | some out =>
        obtain ⟨t,events⟩ := out
        rw [h] at ok
        have eq : events = tests.map Foreign.expected := of_decide_eq_true ok
        rw [eq] at h
        have steps := Foreign.run_iff.mp h
        refine ⟨?_,_,steps,Foreign.all_observed steps⟩
        intro empty;rw [empty] at nonempty;cases nonempty
    · rintro ⟨ne,t,h,_⟩
      rw [Foreign.run_iff.mpr h]
      refine ⟨?_,decide_eq_true (Eq.refl (tests.map Foreign.expected))⟩
      cases tests with
      | nil => exact False.elim (ne rfl)
      | cons => rfl

def checkFor (required : Policy) (p : Program) : Bool :=
  decide (policy p = some required) && evaluate p

theorem check_iff {required p} :
    checkFor required p = true ↔ policy p = some required ∧ Success p := by
  rw [checkFor,Bool.and_eq_true,decide_eq_true_eq,evaluate_iff]

end JsProof.Test262.AsyncFactory
