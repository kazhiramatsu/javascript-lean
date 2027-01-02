import FlowForOfArgumentsFrame
import Test262ForOfArgumentsAliasing

/-!
The iterator takes its current value before formal assignments. It
reads the right side only after those assignments and only then permits
the next-slot mutation. Execution exposes the final argument frame
independently of any postcondition on the collected pairs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfArgumentsComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ForOf.Arguments (Atom Binding Triple Frame Call Visit lookup write num twice doubleAt)
open Objects.Assign (indexKey)
variable {p : Program} {c : Call} {s t : Frame} {v : Visit} {xs : List Visit} {n i : Nat}
open ForOf.Arguments (Visited History)

def visit (c : Call) (i : Nat) : Code Frame Visit :=
  .read fun s => fetch (ForOf.Arguments.lookup s.args i) fun x =>
    (before c i).bind fun _ =>
      .read fun g => fetch (ForOf.Arguments.expected g i c) fun y =>
        (after c (i+1)).bind fun _ => .done ⟨x,y⟩

theorem visit_eq (c : Call) (i : Nat) (s : Frame) :
    effect (visit c i) s = ForOf.Arguments.visit c i s := by
  rw [visit,effect,ForOf.Arguments.visit]
  apply lookup_eq
  intro x
  rw [resume,before_eq]
  apply continue_eq
  intro g
  rw [effect]
  apply lookup_eq
  intro y
  rw [resume,after_eq]
  apply continue_eq
  intro last
  rfl

theorem visit_iff : Trace (visit c i) s v t ↔ Visited c i s v t := by
  rw [Trace,trace_iff,visit_eq,ForOf.Arguments.visited_iff]

theorem length (tr : Trace (visit c i) s v t) (size : s.Length n) : t.Length n :=
  (visit_iff.mp tr).length size

def run (c : Call) : Nat → Nat → Code Frame (List Visit)
  | 0,_ => .done []
  | n+1,i => (visit c i).bind fun v =>
      (run c n (i+1)).bind fun rest => .done (v::rest)

theorem run_eq (c : Call) (n i : Nat) (s : Frame) :
    effect (run c n i) s = ForOf.Arguments.run c n i s := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    rw [run,sequence,visit_eq,ForOf.Arguments.run]
    apply continue_eq
    rintro ⟨y,g⟩
    rw [sequence,ih]
    apply continue_eq
    rintro ⟨ys,t⟩
    rfl

def execute (p : Program) := run p.invocation p.invocation.actuals.length 0

theorem history_iff :
    Trace (execute p) p.begin xs t ↔ History p xs t := by
  rw [Trace,trace_iff,execute,run_eq]
  exact ForOf.Arguments.history_iff

open ForOf.Arguments (exampleCall finalFrame)

theorem mapped (a b c x y z : Atom) :
    let p := exampleCall false a b c x y z
    Trace (execute p) p.begin [⟨a,x⟩,⟨c,y⟩,⟨num 1,z⟩] (finalFrame false a b c) :=
  history_iff.mpr (ForOf.Arguments.aliasing_sloppy ..)

theorem unmapped (a b c x y z : Atom) :
    let p := exampleCall true a b c x y z
    Trace (execute p) p.begin [⟨a,x⟩,⟨b,y⟩,⟨c,z⟩] (finalFrame true a b c) :=
  history_iff.mpr (ForOf.Arguments.aliasing_strict ..)

end JsProof.Test262.ForOfArgumentsComposition
