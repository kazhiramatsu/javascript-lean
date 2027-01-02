import FlowTypedStaticCustomEpoch

/-! The helper visits every selected pair and executes the complete
list of allocation epochs. The immutable-buffer condition applies only
to the short-destination variant of the original profile. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticCustomComposition
open TypedStaticCustom
open TypedStaticValues (State Memory Batch)
open Objects.TypedArrays.Static (End)
open Objects.TypedArrays (Element validate)
open Objects.DataViews (History Admits Encoding Update replay zeros)
open TypedArrayStates (target)
open TypedArrayFamily (Family Factory Features Visits)
open TypedStaticStore (request record)
open Flow.Linear (Code machine effect require require_iff)
open DataViewFlow (Trace)
open GeneratorMeta (key)
open TypedArrayFactoryComposition (followed required build build_iff)
open TypedCtorNewComposition (expect expect_iff)
variable {c : Call} {e : Element} {z : End State} {n : Nat} {b : Batch}
  {family : Family} {short le : Bool} {f : Factory} {start stop : History}
  {task : Epoch} {p : TypedStaticCustom.Program}
open TypedArrayVisits (Across across_iff each)
open Flow.Series (compile)
variable {tasks : List Epoch} {half : Bool} {fs : List Factory}

theorem sequence_iff :
    (Trace (compile (setup f e) tasks) () () () ∧ ∀ x ∈ tasks, Side p f e x) ↔
    Sequence p f e tasks := by
  rw [each]
  induction tasks with
  | nil => exact ⟨fun _ => .done,fun _ => ⟨fun _ no => (nomatch no),fun _ no => nomatch no⟩⟩
  | cons x xs ih =>
    constructor
    · rintro ⟨body,rest⟩
      exact .next (reused_iff.mp ⟨body x (.head _),rest x (.head _)⟩)
        (ih.mp ⟨fun y m => body y (.tail _ m),fun y m => rest y (.tail _ m)⟩)
    · intro seq
      cases seq with
      | next a b =>
        obtain ⟨first,checks⟩ := reused_iff.mpr a
        obtain ⟨more,conditions⟩ := ih.mpr b
        constructor
        · intro y seen
          cases seen with
          | head => exact first
          | tail _ m => exact more y m
        · intro y seen
          cases seen with
          | head => exact checks
          | tail _ m => exact conditions y m

theorem all_iff : All p half fs ↔
    ∀ f ∈ fs, Visits (fun e => Sequence p f e p.tasks) (p.family.elements half) := by
  induction fs with
  | nil => exact ⟨fun _ _ no => (nomatch no),fun _ => .done⟩
  | cons f fs ih =>
    constructor
    · intro all
      cases all with
      | next first rest =>
        intro g m
        cases m with
        | head => exact first
        | tail _ mem => exact ih.mp rest g mem
    · intro ok
      exact .next (ok f (.head _)) (ih.mpr fun g mem => ok g (.tail _ mem))

def Table (p : TypedStaticCustom.Program) (half : Bool) (fs : List Factory) :=
  Across (fun f e => ∀ task ∈ p.tasks, Side p f e task)
    (fun (_ : Unit) f e => compile (setup f e) p.tasks) (p.family.elements half) fs

theorem table_iff : Table p half fs ↔ All p half fs := by
  rw [Table,all_iff]
  apply across_iff
  intro f e
  exact ⟨fun ⟨check,body⟩ => sequence_iff.mp ⟨body (),check⟩,fun seq =>
    ⟨(sequence_iff.mpr seq).2,fun _ => (sequence_iff.mpr seq).1⟩⟩

def Checked (p : TypedStaticCustom.Program) :=
  p.tasks ≠ [] ∧ ∀ flags : Features, (p.short = true → flags.immutable = false) →
    ∀ half, Table p half (schedule p.short flags)

theorem checked_iff : Checked p ↔ Passed p :=
  ⟨fun ⟨live,all⟩ => ⟨live,fun flags off half => table_iff.mp (all flags off half)⟩,
    fun ok => ⟨ok.live,fun flags off half => table_iff.mpr (ok.visits flags off half)⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedStaticCustom.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedStaticCustom.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedStaticCustomComposition
