import JModelIteratorConcatOpen

/-!
A request may cross any number of empty iterables. An item retains the unvisited suffix. Failure clears it without opening another iterator. The record used after yielding is the saved record.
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

variable {A B C : Type}

def pack (p : A × B × C) : (A × B) × C := ((p.1,p.2.1),p.2.2)

theorem packed {x : Option (A × B × C)} {a : A} {b : B} {c : C} :
    x.map pack = some ((a,b),c) ↔ x = some (a,b,c) := by
  constructor
  · cases x with
    | none => intro h; cases h
    | some z =>
      obtain ⟨u,v,w⟩ := z
      intro h
      cases h
      rfl
  · intro h; rw [h]; rfl

theorem bind_map {f : A → Option C} {g : A → Option B} {k : B → C} {x : Option A}
    (same : ∀ a, f a = (g a).map k) : (x >>= f) = (x >>= g).map k := by
  cases x with
  | none => rfl
  | some a => exact same a

abbrev Batch := List Input × Objects.Completion (Option Yielded)

def scan (ops : Hooks (Cell S)) : List Input → Code (Memory S) Batch
  | [] => .done ([],.normal none)
  | i::is => (first ops i).bind fun
    | .normal none => scan ops is
    | .normal (some y) => .done (is,.normal (some y))
    | .typeError => .done ([],.typeError)
    | .throwValue e => .done ([],.throwValue e)

theorem scan_eq (ops : Hooks (Cell S)) (is : List Input) (h : Memory S) :
    effect (scan ops is) h = (Iteration.Concat.scan ops is h).map pack := by
  induction is generalizing h with
  | nil => rfl
  | cons i is ih =>
    rw [scan,sequence,first_eq,Iteration.Concat.scan]
    apply bind_map
    rintro ⟨exit,t⟩
    cases exit with
    | normal y => cases y with
      | none => exact ih t
      | some => rfl
    | _ => rfl

def advance (ops : Hooks (Cell S)) (is : List Input) (r : Record) :
    Code (Memory S) Batch :=
  (Flow.TypedSequence.advance ops r).bind fun
    | .exhausted => scan ops is
    | .item v => .done (is,.normal (some ⟨v,some r⟩))
    | .failed _ .typeError => .done ([],.typeError)
    | .failed _ (.thrown e) => .done ([],.throwValue e)

theorem advance_eq (ops : Hooks (Cell S)) (is : List Input) (r : Record) (h : Memory S) :
    effect (advance ops is r) h = (Iteration.Concat.advance ops is h r).map pack := by
  rw [advance,sequence,Flow.TypedSequence.advance_effect,Iteration.Concat.advance]
  apply bind_map
  rintro ⟨move,t⟩
  cases move with
  | exhausted => exact scan_eq ops is t
  | item => rfl
  | failed atOp why => cases why <;> rfl

variable {ops : Hooks (Cell S)} {is rest : List Input} {r : Record}
  {h t : Memory S} {v : Objects.Completion (Option Yielded)}

theorem scan_iff :
    Ends (scan ops is) h (rest,v) t ↔ Iteration.Concat.Scanned ops is h (rest,v,t) := by
  rw [relation,Flow.Linear.runs_iff,scan_eq,packed,Iteration.Concat.scan_iff]

theorem advance_iff :
    Ends (advance ops is r) h (rest,v) t ↔ Iteration.Concat.Advanced ops is h r (rest,v,t) := by
  rw [relation,Flow.Linear.runs_iff,advance_eq,packed,Iteration.Concat.advance_iff]

end JsProof.JSCert.Registered.ConcatPlan
