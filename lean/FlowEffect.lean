import FlowMachine

/-!
Compile partial state transformers to a common machine. A missing result
has no transition to a final value. An abrupt completion is a result,
with its own state, and a handler can resume in precisely that state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Effect

abbrev Step (W A : Type) := W → Option (A × W)

variable {W Q R A B E : Type} {sys : System W Q R} {s t : W} {a : A}

def Implements (sys : System W Q R) (code : Plan W Q R A) (step : Step W A) : Prop :=
  ∀ {s a t}, Runs sys code s a t ↔ step s = some (a,t)

def sequence (step : Step W A) (next : A → Step W B) : Step W B := fun s =>
  match step s with
  | none => none
  | some (a,u) => next a u

def onSuccess (code : Plan W Q R (Except E A)) (k : A → Plan W Q R (Except E B)) :
    Plan W Q R (Except E B) :=
  code.bind fun
    | .error e => .done (.error e)
    | .ok a => k a

def andThen (step : Step W (Except E A)) (next : A → Step W (Except E B)) :
    Step W (Except E B) :=
  fun s => match step s with
    | none => none
    | some (.error e,u) => some (.error e,u)
    | some (.ok a,u) => next a u

namespace Implements
variable {code : Plan W Q R A} {step : Step W A}

theorem done (v : A) : Implements sys (.done v) (fun s => some (v,s)) := by
  intro s a t
  rw [Runs.done_iff,Option.some.injEq,Prod.mk.injEq]

theorem blocked (why : String) : Implements (A := A) sys (.blocked why) (fun _ => none) := by
  intro s a t
  constructor <;> intro bad <;> cases bad

theorem action (step : Step W A) (why : String) :
    Implements sys (.action step why) step :=
  fun {_ _ _} => Runs.action_iff

theorem send {q : Q} {op : Step W R} (ready : ∀ s, sys.permit q s)
    (body : Implements sys (sys.expand q) op) :
    Implements sys (.send q) op := by
  intro s a t
  rw [Runs.send_iff,body, and_iff_right (ready s)]

theorem bind {k : A → Plan W Q R B} {next : A → Step W B}
    (first : Implements sys code step)
    (rest : ∀ a, Implements sys (k a) (next a)) :
    Implements sys (code.bind k) (sequence step next) := by
  intro s b t
  rw [Runs.bind_iff,sequence]
  constructor
  · rintro ⟨a,u,head,tail⟩
    rw [first.mp head]
    exact (rest a).mp tail
  · cases seen : step s with
    | none => intro bad; cases bad
    | some pair =>
      obtain ⟨a,u⟩ := pair
      exact fun h => ⟨_,_,first.mpr seen,(rest a).mpr h⟩

theorem success {p : Plan W Q R (Except E A)} {f : Step W (Except E A)}
    {k : A → Plan W Q R (Except E B)} {next : A → Step W (Except E B)}
    (first : Implements sys p f) (rest : ∀ a, Implements sys (k a) (next a)) :
    Implements sys (onSuccess p k) (andThen f next) := by
  let g : Except E A → Step W (Except E B) := fun
    | .error e => fun u => some (.error e,u)
    | .ok a => next a
  have pair : Implements sys (onSuccess p k) (sequence f g) := by
    apply first.bind
    intro r
    cases r with
    | ok a => exact rest a
    | error e => exact done (Except.error (α := B) e)
  intro s r t
  rw [pair,sequence,andThen]
  cases f s with
  | none => rfl
  | some pair => rcases pair with ⟨_|_,_⟩ <;> rfl

theorem trace {e : Expansion W Q R} (ok : Implements (plain e) code step) :
    VM.Trace e (VM.start code s) (VM.start (.done a) t) ↔ step s = some (a,t) :=
  VM.execution_iff.trans ok

theorem unique {b : A} {u : W} (ok : Implements sys code step)
    (left : Runs sys code s a t) (right : Runs sys code s b u) : a = b ∧ t = u := by
  have same := Option.some.inj ((ok.mp left).symm.trans (ok.mp right))
  exact Prod.mk.inj same

theorem missing (ok : Implements sys code step) (unknown : step s = none) :
    ¬ Runs sys code s a t := by
  intro h
  rw [ok,unknown] at h
  cases h

end Implements
end JsProof.Flow.Effect
