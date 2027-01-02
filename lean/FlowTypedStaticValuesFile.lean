import FlowTypedStaticValuesObserve

/-! Every element and factory of a block agrees on one abstract
result, while the byte layout is checked independently for each kind.
A file can be split at any complete block boundary. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticValuesComposition
open TypedStaticValues
open Objects.TypedArrays.Static (End)
open Objects.TypedArrays (Element)
open Objects.DataViews (Encoding History Admits)
open TypedArrayStates (target targetId)
open TypedArrayFamily (Factory Features)
open Flow.Linear (Code machine expansion effect sequence fetch require require_iff isolate isolate_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open GeneratorMeta (V key)
open ByteConversions (Column atIndex)
open TypedArrayFactoryComposition (followed required build build_iff)
variable {b : Batch} {h : Memory} {e : Element} {z : End TypedStaticValues.State}
  {xs ys : Column} {p : TypedStaticValues.Program} {le : Bool} {f : Factory}
open TypedSequencePlans (Grid grid_iff finish)
open TypedArrayFamily (Visits)
variable {half : Bool} {fs : List Factory}

theorem visits_iff : VisitsAll b z half fs ↔
    ∀ _ ∈ fs, Visits (Verified b z) (b.g.members half) := by
  induction fs with
  | nil => exact ⟨fun _ _ no => (nomatch no),fun _ => .done⟩
  | cons f fs ih =>
    constructor
    · intro loops
      cases loops with
      | next first rest =>
        intro g mem
        cases mem with
        | head => exact first
        | tail _ pos => exact ih.mp rest g pos
    · intro each
      exact .next (each f (.head _)) (ih.mpr fun g mem => each g (.tail f mem))

def Block (b : Batch) : Prop :=
  ∃ z, ∀ flags : Features, ∀ half,
    Grid (step b) (fun _ _ => finish z) (Post b z) (b.g.factories flags) (b.g.members half)

theorem block_iff : Block b ↔ Completed b := by
  unfold Block Completed
  refine exists_congr fun z => forall_congr' fun flags => forall_congr' fun half => ?_
  exact (grid_iff (good := fun _ e => Verified b z e) (fun _ _ => step_iff)).trans visits_iff.symm

def Ordered : TypedStaticValues.Program → Prop
  | [] => True
  | x::xs => Block x ∧ Ordered xs

theorem append {q : TypedStaticValues.Program} :
    Ordered (p ++ q) ↔ Ordered p ∧ Ordered q := by
  induction p with
  | nil => exact ⟨fun x => ⟨trivial,x⟩,And.right⟩
  | cons x xs ih => rw [List.cons_append,Ordered,Ordered,ih,and_assoc]

theorem ordered_iff : Ordered p ↔ Sequence p := by
  induction p with
  | nil => exact ⟨fun _ => .done,fun _ => trivial⟩
  | cons x xs ih =>
    rw [Ordered,block_iff,ih]
    constructor
    · exact fun ⟨ok,rest⟩ => .next ok rest
    · intro seq
      cases seq with
      | next ok rest => exact ⟨ok,rest⟩

def Checked (p : TypedStaticValues.Program) := p ≠ [] ∧ Ordered p

theorem checked_iff : Checked p ↔ Passed p :=
  ⟨fun ⟨used,all⟩ => ⟨used,ordered_iff.mp all⟩,fun ok => ⟨ok.nonempty,ordered_iff.mpr ok.ordered⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedStaticValues.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedStaticValues.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedStaticValuesComposition
