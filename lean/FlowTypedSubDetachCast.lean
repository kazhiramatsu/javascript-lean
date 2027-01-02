import FlowTypedWindowPrepare
import FlowTypedRangeHooks
import Test262TypedSubDetach

/-! A valueOf hook on the supplied end detaches the receiver after
the original length and byte offset have already been recorded. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSubDetachComposition
open TypedSubDetach
open TypedSpecies (sourceBuffer outputBuffer resultId customId symbol)
open TypedSpeciesDefault (fresh)
open Objects.TypedArrays (Element Witness Capacity)
open Objects.TypedArrays.Species (Arguments number)
open TypedArrayFamily (Family Factory Features)
open Flow.Linear (Code machine effect require)
open DataViewFlow (Trace)
open GeneratorMeta (V key)
open TypedIntrinsic (dispatch dispatches)
variable {p : TypedSubDetach.Program} {e : Element} {f : Factory} {n : Nat}
  {v : V} {h t : Memory}
open Flow.Effect (Implements)
open Flow.Linear (effect_of_implements sequence continue_eq)

def detachEnd (n : Nat) (fn self : V) (args : List V) :
    Code Memory (Objects.Completion V) :=
  require (fn = .object valueId ∧ self = .object argument ∧ args = []) <|
    .read fun s =>
      let x := {s.extra with log:=s.extra.log ++ [.valueOf self]}
      .write {s with extra:=x} <| .read fun m =>
        .write {m with extra:=⟨true,m.extra.log ++ [.detach sourceBuffer]⟩} (.done (.normal (number n)))

theorem detach_end_iff (n fn self args) :
    Implements machine (detachEnd n fn self args) (fun h => (methods n).call h fn self args) := by
  intro h v t
  rw [detachEnd,Flow.Linear.require_iff]
  dsimp only [methods]
  by_cases ok : fn = .object valueId ∧ self = .object argument ∧ args = []
  · rw [ite_eq_left ok,Flow.Runs.read_iff,Flow.Runs.write_iff,Flow.Runs.read_iff,
      Flow.Runs.write_iff,Flow.Runs.done_iff,Option.some.injEq,Prod.mk.injEq]
    obtain ⟨rfl,rfl,rfl⟩ := ok
    dsimp only [detach]
    rw [List.append_assoc]
    exact ⟨And.right,fun same => ⟨⟨rfl,rfl,rfl⟩,same⟩⟩
  · rw [ite_eq_right ok]
    exact ⟨fun bad => False.elim (ok bad.1),fun bad => (nomatch bad)⟩

def coercion (n : Nat) : Flow.Coercion.Methods TypedSubDetach.State Empty Empty :=
  {TypedTransferPlans.methods (dispatch inert) (fun v => decide (v = .object valueId))
    with call:=detachEnd n}

theorem coercion_iff (n : Nat) : Flow.Coercion.Models machine (coercion n) (methods n) :=
  ⟨(TypedTransferPlans.methods_ok (dispatches inert)
    (fun v => decide (v = .object valueId))).get,fun _ _ => rfl,detach_end_iff n⟩

def convert (n : Nat) (v : V) :=
  Flow.Coercion.run (coercion n) Symbols.Constant.toPrimitive.id (some .number) v

theorem converted_iff :
    Trace (convert n (.object argument)) initial (.normal (number n)) (detach initial) ↔
      Converted n :=
  Flow.VM.execution_iff.trans (Flow.Coercion.converts (coercion_iff n))

def port (n : Nat) : Flow.TypedRanges.Port TypedSubDetach.State where
  check := .done none
  scalar _ := .blocked "no fill operation"
  number v := (convert n v).bind fun
    | .normal (.primitive (.number x)) => .done (.normal x)
    | _ => .blocked "expected a numeric result"

theorem models (n : Nat) : Flow.TypedRanges.Models (port n) (ops n) := by
  refine ⟨fun _ => rfl,?_,fun _ _ => rfl⟩
  intro v s
  dsimp only [port,convert,ops]
  rw [sequence,effect_of_implements (Flow.Coercion.run_iff (coercion_iff n) _ _ _)]
  apply continue_eq
  rintro ⟨answer,u⟩
  cases answer with
  | normal x =>
    cases x with
    | primitive d => cases d <;> rfl
    | _ => rfl
  | _ => rfl

def prepare (p : TypedSubDetach.Program) (e : Element) :=
  Flow.TypedWindows.prepare (port p.last) (sample e) (request p)

theorem prepared_iff :
    Trace (prepare p e) initial (.normal (window p)) (detach initial) ↔
      Objects.TypedArrays.Window.Prepared (ops p.last) (sample e) (request p) initial
        (.normal (window p),detach initial) :=
  Flow.TypedWindows.prepare_iff (models p.last)

end JsProof.Test262.TypedSubDetachComposition
