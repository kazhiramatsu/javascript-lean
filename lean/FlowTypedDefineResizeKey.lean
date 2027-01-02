import FlowTypedViewCommit
import Test262TypedDefineResize

/-! ToPropertyKey obtains the user method on the coercion object.
The method performs a resize before returning a number. Convert the
actual returned number to a key using NumberText.render. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedDefineResizeComposition
open TypedViewPlan TypedViewComposition TypedDefineResize
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Objects.Assign (indexKey)
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
open TypedResizeComposition (adjust adjust_iff snapshot snapshot_iff)
variable {e : Element} {le : Bool} {b c : Block} {i n : Nat}
  {p : TypedDefineResize.Program} {a : Case}
open Objects (Heap Key)
open GeneratorMeta (V num)
open TypedViewKey (ops realm runArrow toKey)
open Flow.Linear (effect sequence isolate effect_of_implements)

def invoke (n i : Nat) : V → V → List V → Code (Heap Block) (Objects.Completion V)
  | .object 2,.object 1,[] => .read fun h =>
    (isolate h.extra (adjust 0 n true)).bind fun
      | (true,c) => .write {h with extra:=c} (.done (.normal (num i)))
      | _ => .blocked "resize failed during conversion"
  | _,_,_ => .blocked "unexpected conversion call"

theorem invoke_eq (n i : Nat) (fn self : V) (args : List V) (h : Heap Block) :
    effect (invoke n i fn self args) h = runArrow n i h fn self args := by
  match fn with
  | .object 2 =>
    match self with
    | .object 1 =>
      cases args with
      | nil =>
        rw [invoke,effect,sequence,Flow.Linear.isolate_eq,
          TypedResizeComposition.adjust_effect,runArrow]
        cases Objects.Resizable.resize 0 h.extra n true with
        | mk status t => cases status <;> rfl
      | cons => rfl
    | .object 0 | .object (_+2) | .symbol _ | .primitive _ => rfl
  | .object 0 | .object 1 | .object (_+3) | .symbol _ | .primitive _ => rfl

def methods (n i : Nat) : Flow.Coercion.Methods Block Empty Empty where
  get id k := .read fun h =>
    TypedIntrinsic.read (fun _ _ _ t => (.typeError,t)) id k h.nodes.length
  callable := (ops n i).callable
  call := invoke n i

theorem models (n i : Nat) : Flow.Coercion.Models machine (methods n i) (ops n i) := by
  refine ⟨?_,fun _ _ => rfl,?_⟩
  · intro id k h out u
    exact Flow.Runs.read_iff.trans
      (Flow.OrdinaryAccess.get_iff (TypedIntrinsic.dispatches _) id k
        (.object id) h.nodes.length)
  · intro fn self args h out u
    rw [Flow.Linear.runs_iff,methods,invoke_eq]
    rfl

def convert (n i : Nat) : Code (Heap Block) (Objects.Completion Key) :=
  (Flow.Coercion.run (methods n i) 0 (some .string) (.object 1)).bind fun
    | .normal (.primitive (.number v)) =>
      Flow.Linear.fetch (NumberText.render v) fun text => .done (.normal (.string text))
    | _ => .blocked "key did not resolve to a number"

theorem convert_eq (n i : Nat) (b : Block) :
    effect (convert n i) (realm b) = toKey n i b := by
  rw [convert,sequence,effect_of_implements (Flow.Coercion.run_iff (models n i) _ _ _),toKey]
  apply Flow.Linear.continue_eq
  rintro ⟨status,t⟩
  cases status with
  | normal v =>
    cases v with
    | primitive d =>
      cases d with
      | number z => dsimp only; exact Flow.Linear.lookup_eq (fun _ => rfl)
      | _ => rfl
    | _ => rfl
  | _ => rfl

theorem convert_iff :
    Trace (convert n i) (realm b) (.normal (indexKey i)) (realm c) ↔
      toKey n i b = some (.normal (indexKey i),realm c) := by
  rw [Trace,Flow.Linear.trace_iff,convert_eq]

end JsProof.Test262.TypedDefineResizeComposition
