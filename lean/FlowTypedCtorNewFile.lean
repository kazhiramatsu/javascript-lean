import FlowTypedCtorNewEnter
import FlowTypedArrayVisitsTable
import Test262TypedCtorNew

/-! One ordered action list for every constructor and factory. The
feature condition on unfiltered helpers is inherited from the script
model and prevents treating an immutable factory as mutable. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorNewComposition
open TypedCtorNew
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open TypedArrayFamily (Factory Features)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open Values (Datum)
open Flow.Linear (Code machine expansion fetch require isolate isolate_iff)
open DataViewFlow (Trace)
open Flow (Runs)
open TypedArrayFactoryComposition (followed required)
variable {x : Source} {e src : Element} {le : Bool} {f : Factory}
  {cs : Column} {mem : Bytes} {post : TypedCtorNew.Post} {a : Actual} {b : Buffer} {n : Nat}
open TypedArrayVisits (table expected)
open TypedArrayFamily (Visits)
variable {p : TypedCtorNew.Program} {act : Action} {xs ys : List Action}
  {half : Bool} {fs : List Factory}

def step (e : Element) (f : Factory) (le : Bool) : Action → Code Unit Unit
  | .allocate source post => allocate source e f le post
  | .reject a => reject e f le a

theorem step_iff :
    Trace (step e f le act) () () () ↔ Executed e f le act := by
  cases act with
  | allocate x post =>
    rw [step,allocate_iff]
    constructor
    · exact fun ⟨_,start,ok⟩ => .created start ok
    · intro ok
      cases ok with
      | created start holds => exact ⟨_,start,holds⟩
  | reject a =>
    rw [step,reject_iff]
    exact ⟨Executed.rejected,fun proof => by cases proof; assumption⟩

def run (xs : List Action) (le : Bool) (f : Factory) (e : Element) : Code Unit Unit :=
  Flow.Series.compile (step e f le) xs

theorem append_iff :
    Trace (run (xs ++ ys) le f e) () () () ↔
      Trace (run xs le f e) () () () ∧ Trace (run ys le f e) () () () := by
  rw [run,Trace,Flow.Series.trace_append]
  exact ⟨fun ⟨⟨⟩,first,rest⟩ => ⟨first,rest⟩,fun ⟨first,rest⟩ => ⟨(),first,rest⟩⟩

theorem run_iff :
    Trace (run xs le f e) () () () ↔ Completed e f le xs := by
  induction xs with
  | nil => exact ⟨fun _ => .done,fun _ => .refl⟩
  | cons head tail ih =>
    change Trace ((step e f le head).bind fun _ => run tail le f e) () () () ↔ _
    rw [followed,step_iff,ih]
    exact ⟨fun ⟨first,rest⟩ => .step first rest,
      fun proof => by cases proof with | step act all => exact ⟨act,all⟩⟩

theorem factories_iff :
    Trace (table (run p.steps le) (p.family.elements half) fs)
      () (expected (p.family.elements half) fs) () ↔ Factories p half le fs := by
  have one (f : Factory) (e : Element) :
      Trace (run p.steps le f e) () () () ↔ Completed e f le p.steps := run_iff
  rw [TypedArrayVisits.table_iff one]
  constructor
  · exact fun h => ordered h.2
  · intro rows
    refine ⟨rfl,?_⟩
    induction rows with
    | done => exact fun _ no => nomatch no
    | next seen _ ih =>
      intro which member
      cases member with
      | head => exact seen
      | tail _ rest => exact ih _ rest

def Verified (p : TypedCtorNew.Program) : Prop :=
  p.steps ≠ [] ∧ ∀ flags : Features, (p.via = true → flags.immutable = false) →
    ∀ half le, Trace (table (run p.steps le) (p.family.elements half) (options p.via flags))
      () (expected (p.family.elements half) (options p.via flags)) ()

theorem verified_iff : Verified p ↔ Passed p :=
  ⟨fun h => ⟨h.1,fun flags off half le => factories_iff.mp (h.2 flags off half le)⟩,
    fun h => ⟨h.actions,fun flags off half le => factories_iff.mpr (h.all flags off half le)⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedCtorNew.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,verified_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,verified_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedCtorNew.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedCtorNewComposition
