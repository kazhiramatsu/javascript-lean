import JModelIteratorLiveBody

/-!
Method dispatch consults the table of actual IDs. A bad receiver, wrong argument count or missing method marks the command invalid. Successful methods retain all writes, including writes before a throw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorReplacement
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data Response)
open GeneratorMeta (V key guarded)
open Iteration.Helper (Request)
open IteratorClosure (on closedKey)
open IteratorLive (Body Definition Table Setup Command Wanted)
open IteratorFrom (ObjectResult initial)
open IteratorObserved (Field Fields)
variable {i j fn : ObjectId} {h t : Memory} {result : Objects.Completion V}
  {b : Body} {self v : V} {args : List V} {q : Request} {fixed : Bool} {fs : Table}
  {s z : IteratorLive.State} {st : Setup} {a : Definition} {cmd : Command}
  {commands : List Command} {p : IteratorLive.Program} {out : Response} {want : Wanted}
open Flow.Linear (onBlocked resume_effect)

def invoke (i : ObjectId) (b : Body) (self : V) (args : List V) : Task :=
  insist (decide (self = .object i)) <|
    insist (IteratorLive.arityOK args b.arity) <|
      (update i b.close).bind fun _ => answer i args b.answer

theorem invoke_eq (i : ObjectId) (b : Body) (self : V) (args : List V) (h : Memory) :
    effect (invoke i b self args) h = IteratorLive.invoke i b self args h := by
  rw [invoke,IteratorLive.invoke,Flow.Linear.test]
  apply continue_eq
  rintro ⟨⟩
  rw [Flow.Linear.test]
  apply continue_eq
  rintro ⟨⟩
  rw [sequence,← update_eq,store]
  cases effect (update i b.close) h with
  | none => rfl
  | some pair => obtain ⟨⟨⟩,u⟩ := pair; exact answer_eq i args b.answer u

theorem invoke_iff :
    Ends (invoke i b self args) h result t ↔
      IteratorLive.invoke i b self args h = some (result,t) := by
  rw [relation,Flow.Linear.runs_iff,invoke_eq]

theorem invocation :
    Ends (invoke i b self args) h result t ↔
      self = .object i ∧ IteratorLive.arityOK args b.arity = true ∧
      ∃ u, Ends (update i b.close) h () u ∧ Ends (answer i args b.answer) u result t := by
  rw [invoke,AsyncMachine.checked,decide_eq_true_iff,AsyncMachine.checked,AsyncMachine.bind]
  exact and_congr Iff.rfl (and_congr Iff.rfl
    ⟨fun ⟨(),u,changed,returned⟩ => ⟨u,changed,returned⟩,fun ⟨u,changed,returned⟩ =>
       ⟨(),u,changed,returned⟩⟩)

def fire (i : ObjectId) (fs : Table) (fn : ObjectId) (self : V) (args : List V) : Task :=
  match fs.lookup fn with
  | none => invalid
  | some b => onBlocked (invoke i b self args) invalid

theorem fire_eq (i : ObjectId) (fs : Table) (fn : ObjectId) (self : V) (args : List V)
    (h : Memory) :
    effect (fire i fs fn self args) h = some (IteratorLive.call i fs fn self args h) := by
  rw [fire,IteratorLive.call]
  cases fs.lookup fn with
  | none => rfl
  | some b =>
    dsimp only
    rw [onBlocked,effect,resume_effect,invoke_eq]
    cases IteratorLive.invoke i b self args h <;> rfl

theorem dispatch :
    Ends (fire i fs fn self args) h result t ↔
      Ends (KeyedConstruction.dispatch (IteratorLive.hooks i fs) fn self args) h result t := by
  rw [relation,Flow.Linear.runs_iff,fire_eq,relation,Flow.Linear.runs_iff]
  rfl

theorem clean (ok : Ends (fire i fs fn self args) h result t) (valid : (data t).invalid = false) :
    ∃ body, fs.lookup fn = some body ∧ Ends (invoke i body self args) h result t := by
  rw [relation,Flow.Linear.runs_iff,fire_eq,Option.some.injEq] at ok
  have clean : (data (IteratorLive.call i fs fn self args h).2).invalid = false := by
    rw [ok]
    exact valid
  obtain ⟨body,got,ran⟩ := IteratorLive.called clean
  exact ⟨body,got,invoke_iff.mpr (ran.trans (congrArg some ok))⟩

end JsProof.JSCert.Registered.IteratorReplacement
