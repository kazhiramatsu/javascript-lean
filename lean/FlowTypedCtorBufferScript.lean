import FlowTypedCtorBufferBody

/-!
The unfiltered multi-byte helper iterates over all enabled argument
factories, even though the callback ignores the factory argument.
Only that mode assumes that transferToImmutable is unavailable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedCtorBufferComposition
open Objects TypedArrays Flow.Linear TypedCtorBuffer
open TypedArrayFamily (Features Factory Visits address)
open TypedArrayStates (bufferId targetId)
open TypedArrays.Region (Fault Constructed)
open TypedRegionComposition (Answer)
open DataViewFlow (Trace)
variable {host : Bool} {s t u : State} {e : Element} {b : Backing} {c : Call}
  {q : Claim} {out : Answer} {x : Check} {xs ys : List Check} {p : TypedCtorBuffer.Program}
  {strict : Bool}


open TypedArrayVisits (Report table expected)
variable {half : Bool} {fs : List Factory} {log : Report}

def program (host : Bool) (p : TypedCtorBuffer.Program) (half : Bool) :=
  table (fun _ e => body host e p.body) (p.roster half)

theorem factories_iff :
    Factories host p half fs ↔ ∀ _ ∈ fs, Visits (Visit host p) (p.roster half) := by
  constructor
  · intro all
    induction all with
    | done => exact fun _ h => nomatch h
    | next one _ ih =>
      intro f mem
      cases mem with
      | head => exact one
      | tail _ m => exact ih _ m
  · intro all
    induction fs with
    | nil => exact .done
    | cons f fs ih => exact .next (all _ (.head _)) (ih (fun g m => all g (.tail _ m)))

theorem script_iff :
    Trace (program host p half fs) () log () ↔
      log = expected (p.roster half) fs ∧ Factories host p half fs := by
  rw [program,factories_iff]
  exact TypedArrayVisits.table_iff (fun _ _ => visit_iff)

def File (host : Bool) (p : TypedCtorBuffer.Program) : Prop :=
  ∀ f : Features, (p.wide = true → f.immutable = false) → ∀ half : Bool,
    let options := TypedCtorNew.options p.wide f
    Trace (program host p half options) () (expected (p.roster half) options) ()

theorem file_iff : File host p ↔ Passed host p :=
  ⟨fun file f allowed half => (script_iff.mp (file f allowed half)).2,
   fun all f allowed half => script_iff.mpr ⟨rfl,all f allowed half⟩⟩

theorem check_iff : check host p = true ↔ File host p := verified.trans file_iff.symm

end JsProof.Test262.TypedCtorBufferComposition
