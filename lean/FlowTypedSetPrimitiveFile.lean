import FlowTypedSetPrimitiveRun

/-! Bind a file to its ordered transfer programs, including a separate
path for a concrete disagreement with a declared assertion. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetPrimitiveComposition
open TypedSetPrimitive
open Objects.TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open Flow.Linear (Code effect sequence fetch require)
open GeneratorMeta (V)
open Values (Datum)
variable {h t : Memory} {e : Element} {f : Factory} {k : Family} {n : Nat}
  {v : V} {normalize : Datum → Option Datum}
open Objects.TypedArrays.Transfer (End)
open TypedSetStore (Representative)
open TypedSetStoreComposition (buildBoth both_iff assertResult assert_iff)
open TypedSetGateComposition (Linked)
open TypedArraySetup (factories)
open TypedTransferPlans (each ready)
open DataViewFlow (Trace)
variable {a : Task} {z : End State} {half : Bool} {fs : List Factory}
  {x y : TypedSetPrimitive.Result} {p : TypedSetPrimitive.Program}
open TypedCtorNewComposition (expect expect_iff)
open TypedArrayFactoryComposition (followed)

def Checked (p : TypedSetPrimitive.Program) :=
  Trace ((expect (p.k ≠ .all)).bind fun _ => expect (p.tasks.isEmpty = false)) () () () ∧
  ready (fun n => Flow.Series.compile (fun a => trial p.k a a.expected n) p.tasks) ∧
  ∀ a ∈ p.tasks, Physical p.k a

theorem checked_iff : Checked p ↔ Passed p := by
  rw [Checked,followed,expect_iff,expect_iff,Passed]
  have tests := TypedTransferPlans.paired
    (run := fun n a => trial p.k a a.expected n)
    (side := Physical p.k) (good := fun a => Executes p.k a a.expected)
    (xs := p.tasks) (fun _ => execution_iff)
  rw [tests]
  constructor
  · rintro ⟨⟨fam,active⟩,rows⟩
    refine ⟨fam,fun no => ?_,rows⟩
    rw [no] at active; cases active
  · rintro ⟨fam,nonempty,all⟩
    refine ⟨⟨fam,?_⟩,all⟩
    cases hit : p.tasks with
    | nil => exact False.elim (nonempty hit)
    | cons => rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedSetPrimitive.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedSetPrimitive.passBoth bind comment lex read checked mode)


def Contrary (s : String) (actual expected : TypedSetPrimitive.Result) :=
  actual ≠ expected ∧ ∃ p a, body s = some p ∧ p.tasks = [a] ∧ a.expected = expected ∧
    ready (trial p.k a actual) ∧ Physical p.k a

theorem contrary_iff {s : String} : Contrary s x y ↔ Mismatch s x y := by
  constructor
  · rintro ⟨different,p,a,src,tasks,expected,ok⟩
    exact ⟨different,p,a,src,tasks,expected,execution_iff.mp ok⟩
  · rintro ⟨different,p,a,src,tasks,expected,ok⟩
    exact ⟨different,p,a,src,tasks,expected,execution_iff.mpr ok⟩

theorem excludes {s : String} (bad : Contrary s x y) : ¬ Correct s :=
  (contrary_iff.mp bad).refutes

end JsProof.Test262.TypedSetPrimitiveComposition
