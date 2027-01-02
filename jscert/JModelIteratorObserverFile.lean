import JModelIteratorObserverBorrow

/-!
A valid Script observes log snapshots from the same heap chain. The alternative program checks two foreign receivers including its own observed proxy.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ProxyObserver
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open Iteration.From (Config Handle)
open Iteration.Helper (Request)
open GeneratorMeta (V key flag ascii)
open IteratorTrace (Memory Cell data root setLocal localValue)
open IteratorPlan (Method staticRead iterProto iterCtor)
open IteratorShape (ordinary fromId functionProto)
open IteratorStream (Source)
open IteratorFrom (initial cfg func returnFn)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assignment.Closing (returnKey)
open IteratorObserver (Setup ops proxy)

def scriptCode (p : IteratorObserver.Program) : Code Memory Unit :=
  match p.check with
  | .valid a b same => (create p.setup false).bind fun c => observe c a b same
  | .invalid xs => invalid p.setup xs

theorem code_eq (p : IteratorObserver.Program) :
    store (scriptCode p) initial = p.run := by
  rw [scriptCode,IteratorObserver.Program.run]
  cases p.check with
  | invalid xs => exact invalid_eq _ _
  | valid a b same =>
    dsimp only
    rw [store_bind,create_eq]
    apply continue_eq
    rintro ⟨c,h⟩
    exact observe_eq _ _ _ _ _

def Complete (p : IteratorObserver.Program) := ∃ z, Ends (scriptCode p) initial () z

theorem completed_iff {p : IteratorObserver.Program} {z : Memory} :
    Ends (scriptCode p) initial () z ↔ IteratorObserver.Passed p z := by
  rw [relation,store_iff,code_eq,IteratorObserver.run_iff]

theorem accepted {p : IteratorObserver.Program} : p.both = true ↔ Complete p := by
  rw [IteratorObserver.check_iff]
  exact exists_congr fun _ => completed_iff.symm

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {src : String} {strict : Bool} :
    IteratorObserver.Pass strict src ↔
    Accepted sys w IteratorObserver.lexAll IteratorObserver.parse strict src Complete := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,z,lex,read,ran⟩
    exact ⟨ts,p,lex,read,z,completed_iff.mpr ran⟩
  · rintro ⟨ts,p,lex,read,z,ran⟩
    exact ⟨ts,p,z,lex,read,completed_iff.mp ran⟩

end JsProof.JSCert.Registered.ProxyObserver
