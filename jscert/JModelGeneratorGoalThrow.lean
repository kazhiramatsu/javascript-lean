import JModelGeneratorNext
import JModelGeneratorInvocation
import Test262GeneratorGoal

/-!
Host permission precedes parsing. A parse miss cannot produce a
SyntaxError witness. On a recognized early error the machine allocates
its own error object before reading its inherited constructor
with a two-object search budget.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.DynamicGoal
open Test262 GeneratorGoal Flow.Linear AsyncMachine
open GeneratorMeta (V Store key)
open Values (Text)

def decode {S : Type} (allowed : Bool) (k : Family) (args : List Text) : Code S Status :=
  if allowed then
    fetch (Inner.parse k args) fun s => .done (.permitted s (failure k s))
  else .done .denied

theorem decoded {S : Type} (h : S) (allowed : Bool) (k : Family) (args : List Text) :
    effect (decode allowed k args) h = (compile allowed k args).map (·,h) := by
  cases allowed with
  | false => rfl
  | true =>
    rw [decode,ite_eq_left rfl,Flow.Linear.lookup,compile]
    change (Inner.parse k args >>= fun s => some (.permitted s (failure k s),h)) =
      (Inner.parse k args >>= fun s => some (Status.permitted s (failure k s))).map (·,h)
    cases Inner.parse k args <;> rfl

def allocateError : Code Store V :=
  emit fun h => (.object (thrown h).1,(thrown h).2)

def raiseAt (allowed : Bool) (k : Family) (xs : List Text) (i : Site) : Code Store V :=
  (decode allowed k xs).bind fun
    | .permitted _ (some site) => insist (decide (site = i)) allocateError
    | _ => .blocked "no syntax error at this site"

variable {h u : Store} {k : Family} {xs : List Text} {i : Site} {v : V}

theorem denied (k : Family) (args : List Text) (i : Site) :
    ¬ Ends (raiseAt false k args i) h v u := by
  intro h; cases relation.mp h

theorem signalled (k : Family) (xs : List Text) (i : Site) (h : Store) :
    effect (raiseAt true k xs i) h = signal k xs i h := by
  rw [raiseAt,sequence,decoded,signal]
  cases compile true k xs with
  | none => rfl
  | some result =>
    cases result with
    | denied => rfl
    | permitted s site =>
      cases site with
      | none => rfl
      | some j =>
        dsimp only [Option.map,Option.bind_eq_bind,Option.bind]
        rw [Flow.Linear.test]
        cases decide (j = i) <;> rfl

abbrev identityRead (v : V) : Code Store (Objects.Completion V) :=
  match v with
  | .object id =>
    .action (fun h => Objects.get GeneratorEnter.calls h id (key "constructor") (.object id) 2)
      "missing SyntaxError constructor"
  | _ => .blocked "expected an exception object"

def check (k : Family) (xs : List Text) (i : Site) := (raiseAt true k xs i).bind identityRead

theorem inspected :
    Ends (identityRead (.object (thrown h).1)) (thrown h).2
      (.normal (.object error.ctor)) (thrown h).2 ↔ Observed h := by
  rw [identityRead,action_iff]
  exact Objects.get_iff.symm

theorem raised : Ends (raiseAt true k xs i) h v u ↔
    SyntaxError k xs i ∧ v = .object (thrown h).1 ∧ u = (thrown h).2 := by
  rw [relation,runs_iff,signalled]
  constructor
  · intro ok
    have base := ok
    rw [signal] at base
    obtain ⟨s,seen,site⟩ := GeneratorMeta.unpack base
    cases s with
    | denied => cases site
    | permitted _ found =>
      cases found with
      | none => cases site
      | some j =>
        obtain ⟨_,_,allocated⟩ := GeneratorMeta.unpack site
        cases allocated
        exact ⟨signal_iff.mp ok,rfl,rfl⟩
  · rintro ⟨syntaxRule,rfl,rfl⟩
    exact signal_iff.mpr syntaxRule

theorem caught_iff :
    Ends (check k xs i) h (.normal (.object error.ctor)) (thrown h).2 ↔ Caught k xs i h := by
  rw [check,AsyncMachine.bind]
  constructor
  · rintro ⟨v,u,step,seen⟩
    obtain ⟨reason,rfl,rfl⟩ := raised.mp step
    exact ⟨reason,signal_iff.mpr reason,inspected.mp seen⟩
  · intro ok
    exact ⟨_,_,raised.mpr ⟨ok.syntaxRule,rfl,rfl⟩,inspected.mpr ok.constructorRead⟩

end JsProof.JSCert.Registered.DynamicGoal
