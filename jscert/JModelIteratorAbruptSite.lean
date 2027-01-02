import JModelIteratorAbruptFailure

/-!
Invert the successful dispatch to recover the exact looked-up trap and key. Value failure must allocate a new exception after the done read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorValueFailure
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root Response data)
open GeneratorMeta (V key guarded)
open IteratorPlan (staticRead Method)
variable {h t u z : Memory} {i j fn target handler : ObjectId} {v self : V}
  {n : Nat} {xs args : List V} {k : Key} {answer : Response}
open IteratorProxyValue (Trap Layout layout getKey errorId customId home ops proxy)
open IteratorInputs (userNext callback)
open IteratorClosure (on realm)
open IteratorShape (ordinaryFunction)
open Keyed.Constructor (doneKey valueKey)
open Iteration (Record)
open IteratorClassFields (Plain)
variable {p : IteratorProxyValue.Program} {spec : Trap} {l : Layout}
  {r : Record} {err : ObjectId} {out : Objects.Completion V}
open IteratorProxyValue (trap link)
open Proxies (honorsRead validate)

def reply (spec : Trap) (k : Key) (h : Memory) : Response :=
  if k = .string spec.key then IteratorProxyValue.raise h
  else (.normal (.primitive spec.fallback),h)

theorem routed (distinct : l.target ≠ l.result)
    (ran : Ends (read i spec l l.result k) h out t) (keep : out ≠ .typeError) :
    Ends (pick l l.handler) h (.normal (some l.fn)) h ∧
    validate l.target (reply spec k h) (fun o x => honorsRead x (o.own k)) = some (out,t) := by
  have live : (proxy spec l).link h l.result = .live l.target l.handler :=
    ite_eq_left (decide_eq_true rfl)
  have target : (proxy spec l).link h l.target = .ordinary :=
    ite_eq_right (fun same => distinct (of_decide_eq_true same))
  rw [read_iff,Proxies.get,Proxies.dispatch,live] at ran
  dsimp only at ran
  rw [target] at ran
  dsimp only at ran
  rw [show (proxy spec l).lookup h l.handler .read =
      IteratorProxyValue.lookup l h l.handler .read from rfl,IteratorProxyValue.lookup] at ran
  split at ran
  next selected =>
    constructor
    · rw [pick,relation,Flow.Runs.read_iff,ite_eq_left selected]
      exact .done
    · dsimp only [Outcome.bind] at ran
      rw [show (proxy spec l).read h l.fn l.handler l.target k (.object l.result) =
          trap spec l h l.fn l.handler l.target k (.object l.result) from rfl,
        trap,decide_eq_true (show l.fn = l.fn from rfl),
        decide_eq_true (show l.handler = l.handler from rfl),
        decide_eq_true (show l.target = l.target from rfl),
        decide_eq_true (show Objects.Value.object l.result = .object l.result from rfl)] at ran
      exact ran
  · cases ran
    exact False.elim (keep rfl)

theorem normal (distinct : l.target ≠ l.result)
    (ran : Ends (read i spec l l.result k) h (.normal v) t) :
    k ≠ .string spec.key ∧ v = .primitive spec.fallback ∧ h = t := by
  have effect := (routed distinct ran (by intro bad; cases bad)).2
  rw [reply] at effect
  split at effect
  · rw [IteratorProxyValue.raise] at effect
    cases found : IteratorTrace.instanceOf h customId with
    | none => rw [found] at effect; cases effect
    | some pair => rw [found] at effect; cases pair; cases effect
  next ne =>
    obtain ⟨_,_,valid⟩ := Assign.bind_some_iff.mp effect
    rw [Proxies.checked] at valid
    split at valid
    · cases valid; exact ⟨ne,rfl,rfl⟩
    · cases valid

theorem thrown (distinct : l.target ≠ l.result)
    (ran : Ends (read i spec l l.result k) h (.throwValue (.object err)) t) :
    k = .string spec.key ∧ IteratorProxyValue.raise h = (.throwValue (.object err),t) := by
  have effect := (routed distinct ran (by intro bad; cases bad)).2
  rw [reply] at effect
  split at effect
  next hit =>
    refine ⟨hit,?_⟩
    rw [IteratorProxyValue.raise] at effect ⊢
    cases found : IteratorTrace.instanceOf h customId with
    | none => rw [found] at effect; cases effect
    | some pair => rw [found] at effect; cases pair; cases effect; rfl
  · obtain ⟨_,_,valid⟩ := Assign.bind_some_iff.mp effect
    rw [Proxies.checked] at valid
    split at valid <;> cases valid

end JsProof.JSCert.Registered.IteratorValueFailure
