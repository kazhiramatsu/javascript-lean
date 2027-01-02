import JModelProxyKeyMethods
import Test262ProxyKeyOrder

/-! The trap records the key before reading or modifying the target.
A missing descriptor still contributes one entry. A mismatched trap,
handler or target fails without growing the log. -/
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

def describe (m : Trap) (obj : ObjectId) (k : Key) : Code State Report :=
  .read fun h =>
    match m with
    | .hide => .done (.normal .missing)
    | .read =>
      match h.node obj with
      | none => .done .typeError
      | some o =>
        match o.own k with
        | none => .done (.normal .missing)
        | some d => .done (.normal (.full d))
    | .define => .done .typeError

def inspect (m : Trap) (f j i : ObjectId) (k : Key) : Code State Report :=
  .read fun h =>
    if !receives f j i then .done .typeError else
    match m with
    | .define => .done .typeError
    | _ => .write (record h k none) (describe m i k)

theorem inspect_iff (m f j i k) :
    Feeds (inspect m f j i k) (fun h => getOwn m h f j i k) := by
  intro h c t
  rw [runs_iff,inspect,effect]
  dsimp only [getOwn]
  cases receives f j i with
  | false => rfl
  | true =>
    cases m with
    | hide | define => rfl
    | read =>
      rw [ite_eq_right (by decide : (!true) ≠ true),ite_eq_right (by decide : (!true) ≠ true)]
      dsimp only [describe,effect,ordinary]
      cases (record h k none).node i with
      | none => rfl
      | some o =>
        dsimp only [Option.bind_eq_bind,Option.bind_some,pure,Pure.pure]
        cases o.own k <;> rfl

def change : Define State := fun f j i k d =>
  .read fun h =>
    if !receives f j i then .done .typeError else
    .write (record h k (some d)) (.read fun t =>
      match t.node i with
      | none => .done .typeError
      | some o =>
        match Objects.Properties.define o k d with
        | none => .done (.normal false)
        | some obj => .write (t.setNode i obj) (.done (.normal true)))

theorem change_iff (m) : Invokes change (hooks m) := by
  intro f j i k d h c t
  rw [runs_iff,change,effect]
  dsimp only [hooks,forward]
  cases receives f j i with
  | false => rfl
  | true =>
    rw [ite_eq_right (by decide : (!true) ≠ true),ite_eq_right (by decide : (!true) ≠ true)]
    dsimp only [effect,ordinary]
    cases (record h k (some d)).node i with
    | none => rfl
    | some o =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases Objects.Properties.define o k d <;> rfl

end JsProof.JSCert.Registered.ProxyKeySequence
