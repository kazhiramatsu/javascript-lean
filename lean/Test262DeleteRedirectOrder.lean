import Test262DeleteRedirectConstruct

/-!
The two operand evaluations differ solely in the order of receiver
and computed expression. Both share the actual super() computation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.DeleteRedirect
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open AssignmentProperty (Layout declare)
open Objects.Compound.Property (Expression)
open CompoundEnv (referenceError referenceMatch)
open Delete (current thisName)

open Objects.Compound (chain)

def alternativeRef (home : ObjectId) (receiver expr : Expression State) :
    Deletion.Evaluation State Unit := fun h =>
  chain (expr h) fun name t =>
    chain (receiver t) fun self u => do
      let o ← u.node home
      return (.normal (.inherited (Prototypes.encode o.prototype) name self),u)

def hooks := Delete.hooks CompoundAccess.plain

theorem key_first {home : ObjectId} {receiver expr : Expression State} {h u : World} {e : V}
    (failed : expr h = some (.throwValue e,u)) :
    Deletion.run hooks true (alternativeRef home receiver expr) h = some (.throwValue e,u) := by
  rw [Deletion.run,alternativeRef,failed]; rfl

def standard (msg : Text) :=
  Deletion.run hooks true (Deletion.superRef derived.prototype current (index msg)) start

def changed (msg : Text) :=
  Deletion.run hooks true (alternativeRef derived.prototype current (index msg)) start

def reference := (referenceError start).1
def normal := (referenceError start).2

theorem standard_stops (msg : Text) :
    standard msg = some (.throwValue reference,normal) :=
  Delete.no_this_before_key (h := start) rfl hooks derived.prototype (index msg)

theorem same_as_source {p : Delete.Plan} (plan : Delete.beforeSuper = some p) (msg : Text) :
    p.start = start ∧ p.run = standard msg := by
  rw [standard_stops]
  exact ⟨by cases plan; rfl,(Delete.unbound_stops plan).2.trans
    (by cases plan; rfl)⟩

theorem changed_stops {msg : Text} {u : World} (ok : Constructed msg u) :
    changed msg = some (.throwValue (.object errorId),u) :=
  key_first ok.key_fails

theorem separate (msg : Text) : standard msg ≠ changed msg := by
  obtain ⟨u,ok⟩ := constructed msg
  rw [standard_stops,changed_stops ok]
  intro eq
  have no := ok.not_reference
  have yes : referenceMatch normal reference = true := rfl
  have equal : (Objects.Completion.throwValue (A := Bool) reference,normal) =
      (.throwValue (.object errorId),u) := Option.some.inj eq
  have eqWorld := congrArg Prod.snd equal
  have eqValue := congrArg Prod.fst equal
  change normal = u at eqWorld
  rw [← eqWorld] at no
  injection eqValue with eqValue
  rw [← eqValue] at no
  cases yes.symm.trans no

def mismatch (wanted got : String) : String :=
  if wanted == got then "Expected a " ++ wanted ++
    " but got a different error constructor with the same name"
  else "Expected a " ++ wanted ++ " but got a " ++ got

/-- Names are the public names of the pristine intrinsic and the provided
harness function. The constructor identities themselves come from lookup. -/
def Diagnostic (msg : Text) (message : String) : Prop :=
  standard msg = some (.throwValue reference,normal) ∧
  referenceMatch normal reference = true ∧
  (∃ u, Constructed msg u ∧ changed msg = some (.throwValue (.object errorId),u) ∧
    referenceMatch u (.object errorId) = false) ∧
  standard msg ≠ changed msg ∧ message = mismatch "ReferenceError" "Test262Error"

theorem diagnostic (msg : Text) : Diagnostic msg (mismatch "ReferenceError" "Test262Error") := by
  obtain ⟨u,ok⟩ := constructed msg
  exact ⟨standard_stops msg,rfl,⟨u,ok,changed_stops ok,ok.not_reference⟩,separate msg,rfl⟩
end JsProof.Test262.DeleteRedirect
