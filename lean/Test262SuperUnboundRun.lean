import Test262SuperUnboundRead

/-!
A single resolution hook feeds GetValue, assignment, compound
assignment and post-increment. Replacing only that hook gives the
separate, hypothetical key-first outcome.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperUnbound
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open Objects.Compound (chain)
open Objects.Compound.Property (Expression)
open CompoundAccess (plain constant)
open CompoundEnv (referenceError referenceMatch)
open DeleteRedirect (derived start reference normal operations errorId Constructed)


def index (msg : Text) : Expression State := fun h =>
  match SuperCall.run (operations msg) derived.ctor h with
  | (.stopped _ (some err),u) | (.initializer _ (some err),u) => some (.throwValue err,u)
  | (.normal id,u) => some (.normal (.object id),u)
  | _ => none

abbrev Resolve := World → Option (Outcome State SuperRef.Pending)

def standard (msg : Text) := SuperRef.resolve derived.prototype Delete.current (index msg)

def changed (msg : Text) : Resolve := fun h =>
  chain (index msg h) fun raw t =>
    SuperRef.resolve derived.prototype Delete.current (constant raw) t

def Action.run (msg : Text) (resolve : Resolve) (h : World) : Action → Option (Outcome State V)
  | .read => chain (resolve h) fun ref t =>
      chain (SuperRef.read plain t ref) fun pair u => some (.normal pair.2,u)
  | .assign n =>
    let actions := SuperRef.assignment plain true derived.prototype Delete.current
      (index msg) (constant (num n))
    Objects.Assignment.run {actions with resolve} h
  | .add n =>
    let actions := SuperRef.compound plain true derived.prototype Delete.current
      (index msg) (constant (num n)) CompoundEnv.applyOp
    Objects.Compound.run {actions with resolve} (.binary .add) h
  | .increment =>
    let actions := SuperRef.update plain true derived.prototype Delete.current
      (index msg) Compound.arithmetic Compound.ArithmeticNumber.sum
    Objects.Update.run {actions with resolve} ⟨.inc,.after⟩ h

variable {h t : World} {e : V} {msg : Text} {resolve : Resolve}

theorem failed (bad : resolve h = some (.throwValue e,t)) (a : Action) (text : Text) :
    a.run text resolve h = some (.throwValue e,t) := by
  cases a with
  | read => rw [Action.run,bad];rfl
  | assign => exact Objects.Assignment.run_iff.mpr (.thrown bad)
  | add => exact Objects.Compound.run_iff.mpr (.thrown bad)
  | increment =>
    rw [Action.run]
    dsimp only [Objects.Update.run]
    rw [bad]; rfl

theorem standard_stops (msg : Text) (a : Action) :
    a.run msg (standard msg) start = some (.throwValue reference,normal) :=
  failed (SuperRef.uninitialized (Delete.uninitialized (h := start) rfl)) a msg

theorem changed_stops (invoked : Constructed msg t) (a : Action) :
    a.run msg (changed msg) start = some (.throwValue (.object errorId),t) := by
  have failedIndex : index msg start = some (.throwValue (.object errorId),t) := by
    rw [index,invoked.2.2.2.1.run]
  apply failed
  rw [changed,failedIndex];rfl

theorem separate (msg : Text) (a : Action) :
    a.run msg (standard msg) start ≠ a.run msg (changed msg) start := by
  obtain ⟨_,invoked⟩ := DeleteRedirect.constructed msg
  rw [standard_stops,changed_stops invoked a]
  intro eq
  apply DeleteRedirect.separate msg
  rw [DeleteRedirect.standard_stops,DeleteRedirect.changed_stops invoked]
  have pair : ((Objects.Completion.throwValue reference : Objects.Completion V),normal) =
      (.throwValue (.object errorId),_) := Option.some.inj eq
  have matching := congrArg (fun pair =>
    ((pair.1.map fun _ => true),pair.2)) pair
  exact congrArg some matching
end JsProof.Test262.SuperUnbound
