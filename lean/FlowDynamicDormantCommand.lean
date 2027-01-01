import Test262DynamicPhased
import FlowLinear
import FlowSeries

/-!
Store the complete closure without entering the import expression.
Only the evaluate instruction can delegate to the import host. Function
allocation and the update of its binding or completion are distinct.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.DynamicDormantComposition
open DynamicDormant (Env Request Phase Place Closure Command Host initial environment prelude)
open Flow.Linear (effect fetch insist machine expansion)
open Flow (Runs)

abbrev World (σ : Type) := Env × σ
abbrev Code (σ : Type) := Flow.Linear.Code (World σ)

variable {σ : Type}

def allocate (body : Closure) : Code σ Nat :=
  .read fun (s,x) =>
    .write ({s with functions := s.functions ++ [body]},x) (.done s.functions.length)

def install (place : Place) (id : Nat) : Code σ Unit :=
  .read fun (s,x) =>
    let t := match place with
      | .global key => {s with globals := (key,id) :: s.globals}
      | .lexical key => {s with lexical := (key,id) :: s.lexical}
      | .expression => {s with completion := some (.function id)}
    .write (t,x) (.done ())

def evaluate (host : Host σ) (expr : Request) : Code σ Unit :=
  .read fun (s,x) => fetch (host expr x) fun (id,next) =>
    .write ({s with completion := some (.promise id),entered := s.entered ++ [expr]},next)
      (.done ())

def command (host : Host σ) : Command → Code σ Unit
  | .instantiate place body => (allocate body).bind (install place)
  | .repeatedVar name => .read fun (s,_) =>
    insist (s.globals.any fun entry => decide (entry.1 = name)) (.done ())
  | .evaluate expr => evaluate host expr

def compile (host : Host σ) (code : List Command) : Code σ Unit :=
  Flow.Series.compile (command host) code

theorem installed (place : Place) (body : Closure) (s : Env) (x : σ) :
    Runs machine ((allocate body).bind (install place)) (s,x) () (s.create place body,x) := by
  rw [Flow.Linear.runs_iff]
  cases place <;> rfl

theorem command_eq (host : Host σ) (cmd : Command) (s : Env) (x : σ) :
    effect (command host cmd) (s,x) = (DynamicDormant.step host s x cmd).map (Prod.mk ()) := by
  cases cmd with
  | instantiate place body => exact Flow.Linear.runs_iff.mp (installed place body s x)
  | repeatedVar name =>
    rw [command,effect,DynamicDormant.step]
    dsimp only
    cases s.globals.any (fun entry => decide (entry.1 = name)) <;> rfl
  | evaluate expr =>
    rw [command,evaluate,effect,DynamicDormant.step]
    dsimp only
    rcases host expr x with _|⟨id,y⟩ <;> rfl

theorem compile_eq (host : Host σ) (cmds : List Command) (s : Env) (x : σ) :
    effect (compile host cmds) (s,x) = (DynamicDormant.execute host s x cmds).map (Prod.mk ()) := by
  unfold compile
  induction cmds generalizing s x with
  | nil => rfl
  | cons cmd rest ih =>
    rw [Flow.Series.compile,Flow.Linear.sequence,command_eq,DynamicDormant.execute]
    rcases DynamicDormant.step host s x cmd with _|⟨t,y⟩
    · rfl
    · exact ih t y

def Trace (host : Host σ) (cmds : List Command) (s t : World σ) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start (compile host cmds) s)
    (Flow.VM.start (.done ()) t)

variable {host : Host σ} {xs ys : List Command} {s t : World σ}

theorem trace_iff : Trace host xs s t ↔ DynamicDormant.execute host s.1 s.2 xs = some t := by
  obtain ⟨env,x⟩ := s
  rw [Trace,Flow.Linear.trace_iff,compile_eq]
  dsimp only
  cases DynamicDormant.execute host env x xs with
  | none => exact ⟨fun bad => (nomatch bad),fun bad => (nomatch bad)⟩
  | some u => constructor <;> intro eq <;> cases eq <;> rfl

theorem append : Trace host (xs ++ ys) s t ↔
    ∃ mid, Trace host xs s mid ∧ Trace host ys mid t :=
  Flow.Series.trace_append

theorem Trace.unique {u : World σ} (a : Trace host xs s t) (b : Trace host xs s u) : t = u :=
  Option.some.inj ((trace_iff.mp a).symm.trans (trace_iff.mp b))

end JsProof.Test262.DynamicDormantComposition
