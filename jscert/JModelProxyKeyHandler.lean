import JModelProxyKeyLog

/-! Any successful callback exposes its original identities and
exactly one additional item. Forwarding a definition may change
the heap but cannot change the earlier event prefix. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyKeySequence
open Objects (Heap ObjectId Object Descriptor Key Outcome)
open Objects.Properties (Fields)
open Objects.Integrity (ordinary Task)
open Flow.Effect (Implements)
open Flow.Linear (machine effect runs_iff sequence)
open Flow.ObjectEffect (next chain)
open ProxyTransfer (Code Feeds)
open ProxyCommit (Stage stage)
variable {S A : Type}
open Test262.ProxyKeyOrder
open Test262.IntegrityHandler (target proxy trap handler receives)
variable {m : Trap} {i j f : ObjectId} {h t u : World} {k : Key} {fields : Fields}
open Objects.Proxies (Report)

def port (m : Trap) : ProxyTransfer.Port State :=
  {ProxyTransfer.callbacks (hooks m).base inert with own := inspect m}

theorem callbacks (m) : ProxyTransfer.Models (port m) (hooks m).base inert :=
  {ProxyTransfer.implemented (hooks m).base inert with own := inspect_iff m}

def methods (m : Trap) := internal (hooks m) (port m) change

theorem implemented (m) : Flow.Integrity.Models machine (methods m) (ops m) :=
  models (callbacks m) (change_iff m)

theorem entered {value : Report}
    (step : Stage (inspect m f j i k) h value t) :
    receives f j i = true ∧ t = record h k none := by
  have hit := (inspect_iff m f j i k).mp (stage.mp step)
  dsimp only [getOwn] at hit
  cases rx : receives f j i <;> rw [rx] at hit
  · cases hit
  · refine ⟨rfl,?_⟩
    rw [ite_eq_right (by decide : (!true) ≠ true)] at hit
    cases m with
    | hide => cases hit;rfl
    | define => cases hit
    | read =>
      dsimp only [ordinary] at hit
      cases node : (record h k none).node i <;> rw [node] at hit
      · cases hit
      · rename_i o
        dsimp only [Option.bind_eq_bind,Option.bind_some,pure,Pure.pure] at hit
        cases own : o.own k <;> rw [own] at hit <;> cases hit <;> rfl

theorem recorded {ok : Bool}
    (step : Stage (change f j i k fields) h ok t) :
    receives f j i = true ∧ t.extra = h.extra ++ [(k,some fields)] := by
  rw [stage,runs_iff,change,effect] at step
  cases rx : receives f j i <;> rw [rx] at step
  · cases step
  · refine ⟨rfl,?_⟩
    rw [ite_eq_right (by decide : (!true) ≠ true)] at step
    dsimp only [effect] at step
    cases node : (record h k (some fields)).node i <;> rw [node] at step
    · cases step
    · rename_i o
      dsimp only at step
      cases defined : Objects.Properties.define o k fields <;>
        rw [defined] at step <;> cases step <;> rfl

end JsProof.JSCert.Registered.ProxyKeySequence
