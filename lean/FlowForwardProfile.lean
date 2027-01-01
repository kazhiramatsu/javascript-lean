import FlowForwardProgram
import FlowCompare
import FlowMachine

/-! Compare every intermediate heap in CreateListFromArrayLike with
the reference operations. A missing read, including exhaustion of the
profile's budget, has no derivation to any terminal state. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Forward.Profile
open Objects (Outcome)
open Objects.Assign (indexKey lengthKey)
open Objects.ArraySearch (Ops)
open Objects.FunctionDispatch (ListFrom Invoke)
open Callback (Job)
open Observation (exit)

structure Call where
  target : Nat
  thisArg : Val
  args : List Val

abbrev Code (S A : Type) := Job (Objects.Heap S) Call A
abbrev Sys (S : Type) := System (Objects.Heap S) Call Reply

variable {S A B : Type}

def pack (out : Outcome S A) : Exit A × Objects.Heap S :=
  (exit id out.1,out.2)

def lift (op : Objects.Heap S → Option (Outcome S A)) : Code S A :=
  .action (fun h => (op h).map pack) "unsupported forwarding operation"

def expand (invoke : Invoke S) (c : Call) : Code S Val :=
  lift fun h => invoke h c.target c.thisArg c.args

def reads (ops : Ops S) : Reads (Objects.Heap S) Call where
  get := fun i k => lift fun h => ops.get h i k
  convert := fun v => lift fun h => ops.convert h v

def Match (sys : Sys S) (h : Objects.Heap S) (p : Code S A)
    (ref : Option (Outcome S A)) : Prop :=
  Corresponds sys h p ref pack

variable {sys : Sys S} {h t : Objects.Heap S} {p : Code S A}
  {ref : Option (Outcome S A)} {out : Objects.Completion A}

theorem Match.lifted (op : Objects.Heap S → Option (Outcome S A)) :
    Match sys h (lift op) (op h) :=
  Corresponds.exact_iff.mpr fun _ _ => Runs.action_iff

theorem Match.bind {k : A → Code S B} {next : A → Objects.Heap S → Option (Outcome S B)}
    (head : Match sys h p ref) (tail : ∀ a u, Match sys u (k a) (next a u)) :
    Match sys h (Callback.Algorithm.bind p k) (ref.bind fun r => r.bind next) := by
  apply Corresponds.bind head
  rintro ⟨tag,u⟩ _
  cases tag with
  | normal x => exact tail x u
  | typeError | throwValue => exact .pure rfl

theorem Match.map (head : Match sys h p ref) (f : A → B) :
    Match sys h (Callback.Algorithm.bind p fun x => Callback.Algorithm.pure (f x))
      (ref.map (Outcome.map f)) := by
  rw [show ref.map (Outcome.map f) = ref.bind (fun r => some (r.map f)) by cases ref <;> rfl]
  apply Corresponds.bind head
  rintro ⟨tag,u⟩ _
  cases tag <;> exact .pure rfl

theorem Match.iff (same : Match sys h p ref) :
    Runs sys p h (exit id out) t ↔ ref = some (out,t) := by
  constructor
  · intro ran
    obtain ⟨⟨r,u⟩,hit,eq⟩ := Corresponds.backward same _ _ ran
    have a : r = out := Observation.same_exit (congrArg Prod.fst eq)
    have b : u = t := congrArg Prod.snd eq
    rw [a,b] at hit
    exact hit
  · exact Corresponds.forward same (out,t)

theorem Match.unsupported (same : Match sys h p ref) (bad : ref = none) (v : Exit A) :
    ¬ Runs sys p h v t := by
  intro ran
  obtain ⟨_,hit,_⟩ := Corresponds.backward same _ _ ran
  rw [bad] at hit
  cases hit

theorem walk (ops : Ops S) (i k n fuel : Nat) (h : Objects.Heap S) :
    Match sys h (Forward.walk (reads ops) i k n fuel)
      (Objects.FunctionDispatch.Effects.walk ops i h k n fuel) := by
  induction n generalizing k fuel h with
  | zero => exact Corresponds.pure rfl
  | succ n ih =>
    cases fuel with
    | zero => exact Corresponds.blocked _
    | succ fuel =>
      rw [Forward.walk,Objects.FunctionDispatch.Effects.walk]
      refine (Match.lifted (fun u => ops.get u i (indexKey k))).bind fun x u => ?_
      exact (ih (k+1) fuel u).map (x :: ·)

theorem size (ops : Ops S) (i : Nat) (h : Objects.Heap S) :
    Match sys h (Forward.size (reads ops) i) (Objects.FunctionDispatch.Effects.size ops h i) :=
  (Match.lifted (fun s => ops.get s i lengthKey)).bind fun x _ =>
    Match.lifted (fun s => ops.convert s x)

theorem provide (ops : Ops S) (i fuel : Nat) (h : Objects.Heap S) :
    Match sys h (Forward.provide (reads ops) (some fuel) i)
      (Objects.FunctionDispatch.Effects.provide ops fuel h i) :=
  (size ops i h).bind fun n u => walk ops i 0 (Objects.ArraySearch.toLength n) fuel u

end JsProof.Flow.Forward.Profile
