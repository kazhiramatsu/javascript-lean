import FlowTypedJoinSeparator
import FlowTypedWindowSheet

/-! Both the projected delimiter and the complete join retain the
same heap boundary. Source scripts quantify over both byte orders and
every mutable factory and constructor chosen by the helper. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedJoinComposition
open TypedJoin
open Objects (Heap)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes)
open TypedArrayFamily (Family Factory Features)
open TypedArrayIndex (Snapshot)
open Flow.Linear (Code effect machine)
open Flow.OrdinaryAccess (Dispatcher Dispatches)
open DataViewFlow (Trace)
open Values (Text)
open GeneratorMeta (V)
variable {S : Type} {a : Snapshot} {w : Witness} {e : Element} {f : Factory}
  {le : Bool} {mem : Bytes} {v : V} {out : Objects.Completion Text}
open TypedWindow (Memory)
open TypedRangeComposition (Linked member member_iff present present_iff sequence_iff)
open TypedWindowComposition (Across across_iff)
open TypedFill (Initialized initialized_iff)
variable {p : TypedJoin.Program} {r : Row}

def RowChecks (a : Snapshot) : Row → Prop
  | .normal d s =>
    ∃ sep t, Trace (separate a d) (initial d) (.normal sep) t ∧
      Trace (execute a d) (initial d) (.normal s) t
  | .throwing =>
    Trace (execute a .throwing) (initial .throwing) (thrown Text).1 (thrown Text).2
  | .symbol => Trace (execute a .symbol) (initial .symbol) .typeError (initial .symbol)

theorem row_iff : RowChecks a r ↔ Observed a r := by
  cases r with
  | normal =>
    exact exists_congr fun _ => exists_congr fun _ => and_congr separate_iff execute_iff
  | _ => exact execute_iff

def Conditions (p : TypedJoin.Program) (e : Element) (f : Factory) :=
  Linked "join" method (p.input.sample.request.layout e f) (p.input.sample.record e f).capacity ∧
    ∀ le, ∃ mem, Initialized p.input.sample e f le mem ∧
      ∀ r ∈ p.rows, RowChecks (p.input.sample.snapshot e f le mem) r

theorem visit_iff :
    (Trace (member "join" method e) () () () ∧ Conditions p e f) ↔ Visit p e f := by
  constructor
  · rintro ⟨found,linked,checks⟩
    refine ⟨member_iff.mp ⟨found,linked⟩,fun le => ?_⟩
    obtain ⟨mem,init,rows⟩ := checks le
    exact ⟨mem,initialized_iff.mp init,sequence_iff.mpr fun r j => row_iff.mp (rows r j)⟩
  · intro ok
    obtain ⟨found,linked⟩ := member_iff.mpr ok.lookup
    refine ⟨found,linked,fun le => ?_⟩
    obtain ⟨mem,ready,observed⟩ := ok.run le
    exact ⟨mem,initialized_iff.mpr ready,fun r j => row_iff.mpr (sequence_iff.mp observed r j)⟩

def Checked (p : TypedJoin.Program) :=
  Trace (present p.rows) () () () ∧
    Across p.input.family (fun e _ => member "join" method e) (Conditions p)

theorem checked_iff : Checked p ↔ Passed p := by
  rw [Checked,present_iff,across_iff (goal:=Visit p) (fun _ _ => visit_iff)]
  exact ⟨fun ⟨live,run⟩ => ⟨live,run⟩,fun hit => ⟨hit.nonempty,hit.run⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedJoin.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedJoin.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedJoinComposition
