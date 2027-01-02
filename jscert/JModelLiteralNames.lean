import JModelLiteralObservation
import Test262LiteralMethodScript

/-!
Literal keys bypass identifier lookup. A shorthand key obtains its
right-hand side from the enclosing binding before the data property
is installed. The optional Script completion slot is retained.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.LiteralPlan
open Test262 LiteralMethod Flow.Linear
open GeneratorMeta (num key fn)

def literalKey (name : String) (n : Nat) : Task Report :=
  fresh.bind fun id => (dataProperty id name (num n)).bind fun _ =>
    finishWith (some (.object id))

theorem literal_eq (name : String) (n : Nat) :
    effect (literalKey name n) initial = (literal name n).map packed := by
  rw [literalKey,sequence,fresh,emit_effect,Option.bind_eq_bind,Option.bind_some,sequence,
    data_eq,literal]
  generalize initial.allocate LiteralMethod.fresh = pair
  cases pair with
  | mk id h =>
    dsimp only
    cases data h id (key name) (num n) <;> rfl

def shortRead (name : String) (id : Objects.ObjectId) : Option Nat → Task Report
  | none => finishWith none
  | some k =>
    .read fun t => fetch (value t id (key name)) fun v => record [.same v (num k)]

def short (name : String) (n : Nat) (expected : Option Nat) : Task Report :=
  (saveAs name (num n)).bind fun _ => fresh.bind fun id =>
  .read fun h => fetch (read h name) fun rhs =>
  (dataProperty id name rhs).bind fun _ =>
  (saveAs "object" (.object id)).bind fun _ => shortRead name id expected

theorem short_eq (name : String) (n : Nat) (expected : Option Nat) :
    effect (short name n expected) initial = (shorthand name n expected).map packed := by
  rw [short,sequence,saveAs,emit_effect,Option.bind_eq_bind,Option.bind_some,sequence,
    fresh,emit_effect,Option.bind_eq_bind,Option.bind_some,effect,Flow.Linear.lookup,shorthand]
  generalize (save initial name (num n)).allocate LiteralMethod.fresh = pair
  obtain ⟨id,h⟩ := pair
  dsimp only
  cases read h name with
  | none => rfl
  | some rhs =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [sequence,data_eq]
    cases data h id (key name) rhs with
    | none => rfl
    | some t =>
      cases expected with
      | none => rfl
      | some k =>
        let u := save t "object" (.object id)
        dsimp only [Option.map,Option.bind_eq_bind,Option.bind]
        rw [sequence,saveAs,emit_effect,Option.bind_eq_bind,Option.bind_some,shortRead,effect,
          Flow.Linear.lookup]
        cases value u id (key name) <;> rfl

def anonymousFunction : Task Objects.ObjectId :=
  fresh.bind fun p =>
  (emit fun t => t.allocate (fn GeneratorMeta.functionProto "" 0 [GeneratorMeta.link p true])).bind
    fun f => emit fun u =>
      (f,u.setNode p (LiteralMethod.fresh.put (key "constructor") (.data (.object f) true false true)))

theorem anonymous_eq (h : Store) :
    effect anonymousFunction h = some (anonymous h) := rfl

def closureExpression (n : Nat) : Task Report :=
  (saveAs "await" (num n)).bind fun _ =>
  anonymousFunction.bind fun id => finishWith (some (.object id))

theorem closure_eq (n : Nat) :
    effect (closureExpression n) initial = some (packed (closure n)) := rfl

end JsProof.JSCert.Registered.LiteralPlan
