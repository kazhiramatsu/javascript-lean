import FlowForOfValuesGenerator
import Test262ForOfValuesProgram

/-!
The custom iterator commits the counter change before examining done.
The string iterator groups valid pairs and preserves lone surrogates,
and each segment then drives one iteration of the shared engine.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfValuesComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ForOf (Pull Scalar Exit Final Cursor Client Text)
open ForOf.Sequence (Log incremented finish ready Row afterInner reset)
open ForOfComposition (Actions Models generator generator_model Acts BodyCode Execution)
variable {A : Type} {xs ys : List Scalar}
open ForOf.Sequence (Producer Report Counter Pattern Segments pieces)
open Values.Text (SurrogatePair)
abbrev Program := ForOf.Sequence.Program
variable {p : Program} {r : Report}

def custom (delta limit : Nat) : Actions Counter where
  pull := .read fun s => .write {s with cursor := s.cursor+delta} <|
    .read fun t => .done (if t.cursor = limit then .done else .item (.num t.cursor))
  body x := .read fun s => .write {s with observed := s.observed ++ [x]}
    (.done (.normal (some (.num s.observed.length))))
  cleanup := ⟨.done .absent,.done .primitive⟩

theorem counter_model (delta limit : Nat) :
    Models (custom delta limit) (ForOf.Sequence.custom delta limit) :=
  ⟨fun _ => rfl,fun _ _ => rfl,⟨fun _ => rfl,fun _ => rfl⟩⟩

theorem terminal {s : Counter} {delta limit : Nat} (reached : s.cursor+delta = limit) :
    Trace (custom delta limit).pull s .done (s.bump delta) := by
  rw [Trace,trace_iff,(counter_model delta limit).pull]
  dsimp only [ForOf.Sequence.custom,Counter.bump]
  rw [ite_eq_left reached]

def scan : Text → Query.Op (List Text)
  | [] => .done []
  | [u] => .done [[u]]
  | u::v::tail => if SurrogatePair u v then
      (scan tail).bind fun rest => .done ([u,v]::rest)
    else (scan (v::tail)).bind fun rest => .done ([u]::rest)

theorem scanned : ∀ s, Query.eval (scan s) = some (pieces s)
  | [] => rfl
  | [_] => rfl
  | u::v::tail => by
    rw [scan,pieces]
    by_cases pair : SurrogatePair u v
    · rw [ite_eq_left pair,ite_eq_left pair,Query.bind,scanned tail];rfl
    · rw [ite_eq_right pair,ite_eq_right pair,Query.bind,scanned (v::tail)];rfl

theorem scan_iff {s : Text} {parts : List Text} :
    Trace (scan s) () parts () ↔ Segments s parts := by
  rw [Trace,Query.trace,scanned,Option.some.injEq,ForOf.Sequence.segments_iff]

def values (n : Nat) : Producer → Query.Op (List Scalar)
  | .generate xs => ordinary xs
  | .custom delta limit =>
    (ForOfComposition.execute (custom delta limit) [] (n+1) .undef {}).bind fun out =>
      .done out.state.observed
  | .string s => (scan s).bind fun parts =>
      generate (log id (fun i => .num (i+1))) (parts.map Completions.Scalar.text)

theorem values_eq (n : Nat) (source : Producer) :
    Query.eval (values n source) = source.values n := by
  cases source with
  | generate xs => rw [values,ordinary_eq,Producer.values,ForOf.Sequence.ordinary_exact]
  | custom delta limit =>
    rw [values,Query.bind,ForOfComposition.execute_eq (counter_model ..),
      Producer.values,ForOf.Sequence.generic]
    cases ForOf.pump (ForOf.Sequence.custom delta limit) [] (n+1) .undef {} <;> rfl
  | string s =>
    rw [values,Query.bind,scanned,ForOf.Sequence.text_values]
    dsimp only [Bind.bind,Option.bind]
    rw [generated (acts _ _),ForOf.Sequence.unchanged];rfl

def evaluate : Program → Query.Op Report
  | .flat x _ n => (values n x).bind fun result => .done (.flat result)
  | .nested xs _ _ => (grid xs xs).bind fun result => .done (.nested result)

theorem evaluated (p : Program) (r : Report) :
    Trace (evaluate p) () r () ↔ ForOf.Sequence.evaluate p = some r := by
  rw [Trace,Query.trace]
  cases p with
  | flat x _ n =>
    rw [evaluate,Query.bind,values_eq,ForOf.Sequence.evaluate]
    cases x.values n <;> rfl
  | nested xs =>
    rw [evaluate,Query.bind,grid_eq,ForOf.Sequence.evaluate]
    cases ForOf.Sequence.grid xs xs <;> rfl

end JsProof.Test262.ForOfValuesComposition
