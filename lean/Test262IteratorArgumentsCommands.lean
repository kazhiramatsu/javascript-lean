import Test262IteratorArgumentsProtocol

/-!
The helper methods themselves have no formal argument. Their callers
may pass extra side-effect-free literals, which have already been
evaluated. Dispatch still reads and checks the method on the helper
object itself. The arguments of nested user methods pass through the
separate call hooks and are checked inside the methods.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorArguments
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method Binding staticRead hidden iterProto)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration.Helper (Request)
open IteratorTrace (Cell Memory Response data save stuck root arrayProto helperProto)
open Iteration (Record)
open IteratorTrace (localValue setLocal bump dispatch)
open IteratorStream (Env)

def intrinsic : Request → ObjectId
  | .next => IteratorTrace.nextFn
  | .leave => IteratorTrace.returnFn

def enter (s : State) (i : ObjectId) (q : Request) (_extra : List V) : Option Response :=
  dispatch (hooks s) s.heap i q

theorem extras (s : State) (i : ObjectId) (q : Request) (a b : List V) :
    enter s i q a = enter s i q b := rfl

def resultMatches (h : Memory) (v : V) : Option Datum → Bool
  | none => true
  | some d =>
    match v with
    | .object i => decide (staticRead h i valueKey = some (.primitive d))
    | _ => false

def request (s : State) (q : Query) : Option State := do
  let .object i ← localValue s.heap "it" | none
  guard (decide (staticRead s.heap i (IteratorTrace.property q.request) =
    some (.object (intrinsic q.request))))
  let (.normal v,h) ← enter s i q.request (q.args.map Value.primitive) | none
  guard (!(data h).invalid && resultMatches h v q.expected)
  return saveHeap s h

def Requested (s : State) (q : Query) (t : State) :=
  ∃ i v h, localValue s.heap "it" = some (.object i) ∧
    staticRead s.heap i (IteratorTrace.property q.request) = some (.object (intrinsic q.request)) ∧
    IteratorTrace.Dispatched (hooks s) s.heap i q.request (.normal v,h) ∧
    (data h).invalid = false ∧ resultMatches h v q.expected = true ∧ t = saveHeap s h

theorem request_iff {s q t} : request s q = some t ↔ Requested s q t := by
  constructor
  · intro ok
    obtain ⟨base,lookup,rest⟩ := unpack ok
    cases base with
    | object i =>
      obtain ⟨_,get,rest⟩ := unpack rest
      obtain ⟨⟨exit,h⟩,ran,rest⟩ := unpack rest
      cases exit with
      | normal v =>
        obtain ⟨_,checked,eq⟩ := unpack rest
        obtain ⟨valid,same⟩ := Bool.and_eq_true_iff.mp (guarded checked)
        cases eq
        exact ⟨i,v,h,lookup,of_decide_eq_true (guarded get),IteratorTrace.dispatch_iff.mp ran,
          (by cases hit : (data h).invalid; rfl; rw [hit] at valid; cases valid),same,rfl⟩
      | _ => cases rest
    | _ => cases rest
  · rintro ⟨i,v,h,lookup,get,ran,valid,observed,rfl⟩
    have g : (guard (decide (staticRead s.heap i (IteratorTrace.property q.request) =
        some (.object (intrinsic q.request)))) : Option Unit) = some () := by
      rw [decide_eq_true get];rfl
    have k : (guard (!(data h).invalid && resultMatches h v q.expected) : Option Unit) = some () := by
      rw [valid,observed];rfl
    exact repack lookup (repack g (repack (IteratorTrace.dispatch_iff.mpr ran) (repack k rfl)))

def setup (s : State) : Command → Option State
  | .count x n => declare s x (.primitive (.number n))
  | .object spec => literal s spec
  | .function x f => function s x f
  | _ => none

def run (s : State) : Command → Option State
  | .bind p => launch s p
  | .invoke q => request s q
  | .same x d => do
    guard (decide (localValue s.heap x = some (.primitive d)))
    return s
  | cmd => setup s cmd

def Step (s t : State) : Command → Prop
  | .bind p => Launched s p t
  | .invoke q => Requested s q t
  | .same x d => localValue s.heap x = some (.primitive d) ∧ t = s
  | cmd => setup s cmd = some t

theorem step_iff {s z cmd} : run s cmd = some z ↔ Step s z cmd := by
  cases cmd with
  | same x d =>
    constructor
    · intro ok
      obtain ⟨_,hit,eq⟩ := unpack ok
      cases eq
      exact ⟨of_decide_eq_true (guarded hit),rfl⟩
    · rintro ⟨yes,rfl⟩
      rw [run,decide_eq_true yes];rfl
  | bind => exact launch_iff
  | invoke => exact request_iff
  | _ => rfl
end JsProof.Test262.IteratorArguments
