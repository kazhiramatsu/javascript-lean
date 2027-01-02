import FlowEvalOtherRealmSetup
import FlowEvalObject
import Test262EvalForeign

/-!
Create both lexical realms independently. The home frame declares
a non-configurable x and a local alias named eval. Only an indirect
call can install the configurable x in a foreign script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalForeignComposition
open Flow.Linear
open GeneratorMeta (V key ascii num)
open Values (Text)
open EvalCells (Store top root inside localFrame localId)
open EvalCellsComposition (readValue readValue_iff readValue_eq reserve declare declare_eq)
open EvalOtherRealm (Realm Realms evalId otherRef otherEvalRef reference fresh)
open EvalOtherRealmComposition (atRealm at_eq at_iff indirect routed allocate)
open EvalForeign (text allocated before after home away finalState)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique lift_store)
variable {s t u : Store} {w z : Realms} {v : V} {caller : Bool} {code outer remote : Text}
  {p : EvalForeign.Program}

def globals : Projection Objects.Object Store :=
  projection (fun s => s.script.globals)
    (fun s g => {s with script := {s.script with globals := g}})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def install (name : String) (v : V) (del : Bool) : Code Store Unit :=
  globals.lift id <| (AnnexEvalComposition.declare (key name) del).bind fun _ =>
    EvalObject.put (key name) v

theorem install_eq (name v del s) : store (install name v del) s =
    EvalForeign.install s name v del := by
  rw [install,lift_store,store_then,AnnexEvalComposition.declare_eq,EvalForeign.install]
  dsimp only [globals,projection]
  cases LexicalDynamic.declare s.script.globals (key name) del with
  | none => rfl
  | some a =>
    dsimp only [Bind.bind,Option.bind]
    rw [EvalObject.put_eq]
    cases LexicalDynamic.put a (key name) v <;> rfl

def emit : EvalTransfer.Compiler Text Store := fun direct strict value =>
  insist (!direct && !strict) <|
    (install "x" (text value) true).bind fun _ => .done .empty

theorem modeled : EvalTransfer.Models EvalForeign.engine emit := by
  intro direct strict value s
  unfold emit
  rw [test]
  apply continue_eq
  intro _
  rw [resume,install_eq]
  rfl

def launch (outer : Text) : Code Realms Unit :=
  (atRealm .home allocate).bind fun ids =>
    (atRealm .home (install "x" (text outer) false)).bind fun _ =>
      (atRealm .home (declare "result")).bind fun _ =>
        (atRealm .other (readValue top root "eval")).bind fun
          | .object id => require (reference ids.2 = some (.other,id)) <|
            atRealm .home (reserve localId "eval" (.object ids.2))
          | _ => .blocked "expected a foreign eval"

theorem launched (outer) : Trace (launch outer) ⟨fresh,fresh⟩ () (before outer) := by
  rw [Trace,trace_iff]; rfl

theorem launch_iff : Trace (launch outer) ⟨fresh,fresh⟩ () z ↔
    EvalForeign.Imported outer ∧ z = before outer :=
  ⟨fun ok => ⟨⟨EvalForeign.launched _,EvalForeign.localEval _⟩,(unique ok (launched _)).2⟩,
    fun ⟨_,eq⟩ => eq.symm ▸ launched _⟩

end JsProof.Test262.EvalForeignComposition
