import FlowLinear
import FlowClassEvents

/-!
Execute independent local experiments in source order. The value
observed by a predicate is the actual receipt. Splitting between
experiments preserves order and multiplicity, including repetitions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Flow.Linear.Sample


variable {A C : Type} {step : C → Code Unit A} {k : A → Code Unit Unit}
  {x : Code Unit A} {c : C} {xs ys : List C} {a : A} {log : List A}

abbrev Seen (code : Code Unit A) (a : A) :=
  VM.Trace expansion (VM.start code ()) (VM.start (.done a) ())

def retain (x : Code Unit A) (k : A → Code Unit Unit) : Code Unit A :=
  x.bind fun a => (k a).bind fun _ => .done a

theorem retain_iff : Seen (retain x k) a ↔ Seen x a ∧ Seen (k a) () := by
  rw [Seen,retain,VM.execution_iff,Runs.bind_iff]
  constructor
  · rintro ⟨v,⟨⟩,one,last⟩
    obtain ⟨⟨⟩,⟨⟩,test,done⟩ := Runs.bind_iff.mp last
    cases done
    exact ⟨VM.execution_iff.mpr one,VM.execution_iff.mpr test⟩
  · rintro ⟨one,test⟩
    exact ⟨_,(),VM.execution_iff.mp one,Runs.bind_iff.mpr ⟨(),(),VM.execution_iff.mp test,.done⟩⟩

theorem nil : Seen (Events.compile step []) log ↔ log = [] := by
  rw [Seen,VM.execution_iff]
  constructor
  · intro done;cases done;rfl
  · rintro rfl;exact .done

theorem cons : Seen (Events.compile step (c::xs)) log ↔
    ∃ a tail, Seen (step c) a ∧ Seen (Events.compile step xs) tail ∧ log = a::tail := by
  rw [Seen,VM.execution_iff,Events.cons]
  constructor
  · rintro ⟨a,⟨⟩,tail,first,last,eq⟩
    exact ⟨a,tail,VM.execution_iff.mpr first,VM.execution_iff.mpr last,eq⟩
  · rintro ⟨a,tail,first,last,eq⟩
    exact ⟨a,(),tail,VM.execution_iff.mp first,VM.execution_iff.mp last,eq⟩

theorem append : Seen (Events.compile step (xs ++ ys)) log ↔
    ∃ left right, Seen (Events.compile step xs) left ∧
      Seen (Events.compile step ys) right ∧ log = left ++ right := by
  rw [Seen,Events.trace_append]
  exact ⟨fun ⟨a,⟨⟩,b,x,y,z⟩ => ⟨a,b,x,y,z⟩,fun ⟨a,b,x,y,z⟩ => ⟨a,(),b,x,y,z⟩⟩

theorem each (done : Seen (Events.compile step xs) log) (mem : c ∈ xs) :
    ∃ a ∈ log, Seen (step c) a := by
  induction xs generalizing log with
  | nil => cases mem
  | cons x xs ih =>
    obtain ⟨a,tail,first,last,rfl⟩ := cons.mp done
    cases mem with
    | head => exact ⟨_,.head _,first⟩
    | tail _ inside =>
      obtain ⟨v,hit,ran⟩ := ih last inside
      exact ⟨v,.tail _ hit,ran⟩

end JsProof.Flow.Linear.Sample
