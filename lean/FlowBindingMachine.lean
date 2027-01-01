import FlowBindingPattern

/-! Install the recursive requests once. Correctness of an inner pattern
follows by induction on the profile's existing pattern budget. The machine
itself has no additional search cutoff. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.BindingComposition
open Destructuring
open Flow (Runs)
open Flow.Effect (Implements)

def expansion : Flow.Expansion State Task Reply
  | .setup x => atomStep (initial x)
  | .check h t => atomStep (test h t)
  | .destructure n p v => pattern n p v
  | .finish c r => finish c r

def machine : Engine := Flow.plain expansion

theorem setup_exact (x : Setup) : Exact machine (.send (.setup x)) (initial x) :=
  Implements.send (fun _ => trivial) (atomic _)

theorem test_exact (h : Bool) (t : Test) :
    Exact machine (.send (.check h t)) (test h t) :=
  Implements.send (fun _ => trivial) (atomic _)

theorem closed : Closing machine :=
  fun c r => Implements.send (fun _ => trivial) (finish_exact c r)

theorem nested (n : Nat) : Nested machine n := by
  induction n with
  | zero =>
    intro p v
    apply Implements.send (fun _ => trivial)
    exact unavailable
  | succ n ih =>
    intro p v
    apply Implements.send (fun _ => trivial)
    exact layer ih closed p v

def destructure := descend 24

theorem binding_exact (p : Pattern) (v : Destructuring.Value) :
    Exact machine (destructure p v) (bindValue p v) :=
  nested 24 p v

theorem iteration_failed (s : State) (e : Error) (method : ReturnMethod)
    (x : String) (rest : List Pattern) (n : Nat) :
    Runs machine (items n (.bind x :: rest) (.custom (.raise e) method)) s
      (.error e) ((s.push (.step true)).push (.interrupt e)) :=
  (items_exact (nested n) closed _ _).mpr (no_close_after_step_error _ _ _ _ _ _)

theorem initialization_failed (s : State) (x : String) (rest : List Pattern)
    (v : Destructuring.Value) (vs : List Destructuring.Value) {n e t}
    (bad : Runs machine (descend n (.bind x) v) (s.push (.step true)) (.error e) t) :
    Runs machine (items n (.bind x :: rest) (.array (v :: vs))) s
      (.error e) (t.push .close) :=
  (items_exact (nested n) closed _ _).mpr
    (close_after_binding_error s _ _ _ _ _ ((nested n _ _).mp bad))

def sequence (op : A → Task) : List A → Code Unit
  | [] => .done (.ok ())
  | x :: xs => next (.send (op x)) fun _ => sequence op xs

variable {A : Type} {op : A → Task} {f : A → Action Unit} {s t : State}

theorem sequence_exact (single : ∀ x, Exact machine (.send (op x)) (f x)) (xs : List A) :
    Exact machine (sequence op xs) (commands f xs) := by
  induction xs with
  | nil => exact value ()
  | cons x xs ih =>
    rw [sequence,commands]
    exact chain (single x) fun _ => ih

theorem steps (single : ∀ x, Exact machine (.send (op x)) (f x)) (xs : List A) :
    Runs machine (sequence op xs) s (.ok ()) t ↔ Sequence f s xs t :=
  (sequence_exact single _).trans sequence_iff

/-- A split reveals the actual intermediate bindings and heap. -/
theorem split (xs ys : List A) :
    Runs machine (sequence op (xs ++ ys)) s (.ok ()) t ↔
    ∃ u, Runs machine (sequence op xs) s (.ok ()) u ∧
      Runs machine (sequence op ys) u (.ok ()) t := by
  have cons (x : A) (more : List A) (a b : State) :
      Runs machine (sequence op (x :: more)) a (.ok ()) b ↔
      ∃ u, Runs machine (.send (op x)) a (.ok ()) u ∧
        Runs machine (sequence op more) u (.ok ()) b := by
    rw [sequence,next,Flow.Effect.onSuccess,Runs.bind_iff]
    constructor
    · rintro ⟨r,u,first,last⟩
      cases r with
      | ok => exact ⟨_,first,last⟩
      | error => cases last
    · rintro ⟨u,first,last⟩
      exact ⟨_,_,first,last⟩
  induction xs generalizing s with
  | nil =>
    constructor
    · exact fun h => ⟨s,.done,h⟩
    · rintro ⟨_,left,right⟩; cases left; exact right
  | cons x xs ih =>
    rw [List.cons_append,cons]
    constructor
    · rintro ⟨a,head,rest⟩
      obtain ⟨b,tail,right⟩ := ih.mp rest
      exact ⟨_,(cons _ _ _ _).mpr ⟨_,head,tail⟩,right⟩
    · rintro ⟨a,left,right⟩
      obtain ⟨b,head,tail⟩ := (cons _ _ _ _).mp left
      exact ⟨_,head,ih.mpr ⟨_,tail,right⟩⟩

end JsProof.Test262.BindingComposition
