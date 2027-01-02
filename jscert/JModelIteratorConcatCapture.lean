import JModelIteratorDispose
import ObjectIteratorConcat

/-!
Iterator.concat acquires each @@iterator method before any one of them may be called. Lookup can run a getter. Its heap, including a thrown completion, determines the next action.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ConcatPlan
open Test262 Objects
open Assignment.Closing (Hooks)
open Iteration (Record Move)
open Iteration.Concat (Input)
open Iteration.Helper (Cell Memory Segment Answer Request phase finish finishClose completed Yielded)
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq)
variable {S : Type}

def capture (ops : Hooks S) (sym : SymbolId) : Objects.Value → Code (Heap S) (Objects.Completion Input)
  | .object i => (KeyedConstruction.read ops i (.symbol sym)).bind fun r =>
    .read fun t => .done (Iteration.Concat.methodOf ops i (r,t)).1
  | _ => .done .typeError

theorem capture_eq (ops : Hooks S) (sym : SymbolId) (v : Objects.Value) (h : Heap S) :
    effect (capture ops sym v) h = Iteration.Concat.capture ops sym h v := by
  cases v with
  | primitive | symbol => rfl
  | object i =>
    rw [capture,sequence,KeyedConstruction.read_eq,Iteration.Concat.capture]
    cases Objects.get ops.call h i (.symbol sym) (.object i) h.nodes.length with
    | none => rfl
    | some p =>
      obtain ⟨r,t⟩ := p
      cases r with
      | throwValue | typeError => rfl
      | normal a =>
        cases a with
        | primitive | symbol => rfl
        | object f =>
          dsimp only [Option.map,Option.bind_eq_bind,Option.bind,effect,Iteration.Concat.methodOf]
          cases ops.callable t f <;> rfl

theorem capture_iff {ops : Hooks S} {sym : SymbolId} {v : Objects.Value}
    {h t : Heap S} {r : Objects.Completion Input} :
    Ends (capture ops sym v) h r t ↔ Iteration.Concat.Acquired ops sym h v (r,t) := by
  rw [relation,Flow.Linear.runs_iff,capture_eq,Iteration.Concat.capture_iff]

def prepare (ops : Hooks S) (sym : SymbolId) :
    List Objects.Value → Code (Heap S) (Objects.Completion (List Input))
  | [] => .done (.normal [])
  | v::vs => (capture ops sym v).bind fun
    | .normal i => (prepare ops sym vs).bind fun r => .done (r.map (i :: ·))
    | .typeError => .done .typeError
    | .throwValue e => .done (.throwValue e)

theorem prepare_eq (ops : Hooks S) (sym : SymbolId) (vs : List Objects.Value) (h : Heap S) :
    effect (prepare ops sym vs) h = Iteration.Concat.prepare ops sym h vs := by
  induction vs generalizing h with
  | nil => rfl
  | cons v vs ih =>
    rw [prepare,sequence,capture_eq,Iteration.Concat.prepare]
    apply continue_eq
    rintro ⟨r,t⟩
    cases r with
    | typeError | throwValue => rfl
    | normal i =>
      dsimp only
      rw [sequence,ih]
      cases Iteration.Concat.prepare ops sym t vs <;> rfl

theorem prepare_iff {ops : Hooks S} {sym : SymbolId} {vs : List Objects.Value}
    {h t : Heap S} {r : Objects.Completion (List Input)} :
    Ends (prepare ops sym vs) h r t ↔ Iteration.Concat.Prepared ops sym h vs (r,t) := by
  rw [relation,Flow.Linear.runs_iff,prepare_eq,Iteration.Concat.prepare_iff]

theorem ordered {ops : Hooks S} {sym : SymbolId} {vs : List Objects.Value}
    {h t : Heap S} {pending : List Input}
    (ran : Ends (prepare ops sym vs) h (.normal pending) t) :
    pending.map (fun x => Objects.Value.object x.receiver) = vs :=
  Iteration.Concat.order (prepare_iff.mp ran)

end JsProof.JSCert.Registered.ConcatPlan
