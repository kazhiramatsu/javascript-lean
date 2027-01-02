import JModelIteratorFromApply
import JModelIteratorFromHandle
import Test262IteratorFrom

/-!
The primitive and object branches use one conversion machine and the same checked callback table. User arguments are supplied at the wrapper boundary and omitted when invoking the captured method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.FromClient
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open Iteration.From (Config Handle)
open Iteration.Helper (Request)
open GeneratorMeta (V key flag)
open IteratorTrace (Memory Cell data root setLocal localValue)
open IteratorPlan (Method staticRead iterProto iterCtor)
open IteratorShape (ordinary fromId functionProto)
open IteratorStream (Source)
open IteratorFrom (initial cfg hooks slot property fn onResult)
open Keyed.Constructor (nextKey valueKey doneKey)

def convert (env : IteratorFrom.Env) (holder : ObjectId) (v : V) : Code Memory (Objects.Completion Handle) :=
  .read fun h =>
    insist (decide (staticRead h holder (key "from") = some (.object fromId))) <|
    insist (decide (staticRead h iterCtor (key "prototype") = some (.object iterProto))) <|
      (IteratorConversion.run (hooks env) cfg v).bind fun out =>
        .read fun z => insist (!(data z).invalid) (.done out)

theorem convert_eq (env : IteratorFrom.Env) (holder : ObjectId) (v : V) (h : Memory) :
    effect (convert env holder v) h = IteratorFrom.convert env holder h v := by
  rw [convert,effect,Flow.Linear.test,Flow.Linear.test,sequence,IteratorConversion.run_eq,
      IteratorFrom.convert]
  apply continue_eq
  intro _
  apply continue_eq
  intro _
  apply continue_eq
  rintro ⟨r,z⟩
  rw [effect,Flow.Linear.test]
  rfl

def make (env : IteratorFrom.Env) (v : V) : Code Memory Handle :=
  (convert env iterCtor v).bind fun
    | .normal w => .done w
    | _ => .blocked "expected Iterator.from to succeed"

theorem make_eq (env : IteratorFrom.Env) (v : V) (h : Memory) :
    effect (make env v) h = IteratorFrom.make env h v := by
  rw [make,sequence,convert_eq,IteratorFrom.make]
  apply continue_eq
  rintro ⟨r,t⟩
  cases r <;> rfl

def method (env : IteratorFrom.Env) (w : Handle) (self : V) (q : Request) (_args : List V) :
    Code Memory (Objects.Completion V) := IteratorWrapper.invoke (hooks env) root (slot w self) q

theorem method_eq (env : IteratorFrom.Env) (w : Handle) (self : V) (q : Request) (args : List V) (h : Memory) :
    effect (method env w self q args) h = IteratorFrom.method env w self q args h :=
  IteratorWrapper.invoke_eq _ _ _ _ _

theorem ignores_arguments (env : IteratorFrom.Env) (w : Handle) (self : V) (q : Request) (args : List V) :
    method env w self q args = method env w self q [] := rfl

def request (env : IteratorFrom.Env) (w : Handle) (q : Request) (args : List Values.Datum) : Code Memory V :=
  .read fun h =>
    insist (decide (staticRead h w.id (property q) = some (.object (fn q)))) <|
      (method env w (.object w.id) q (args.map Objects.Value.primitive)).bind fun
        | .normal v => .read fun t => insist (!(data t).invalid) (.done v)
        | _ => .blocked "unexpected wrapper failure"

theorem request_eq (env : IteratorFrom.Env) (w : Handle) (q : Request) (args : List Values.Datum) (h : Memory) :
    effect (request env w q args) h = IteratorFrom.request env w h q args := by
  rw [request,effect,Flow.Linear.test,sequence,method_eq,IteratorFrom.request]
  apply continue_eq
  intro _
  apply continue_eq
  rintro ⟨r,t⟩
  cases r with
  | normal => dsimp only; rw [effect,Flow.Linear.test]; rfl
  | _ => rfl

theorem requested {env : IteratorFrom.Env} {w : Handle} {q : Request} {args : List Values.Datum}
    {h t : Memory} {v : V} (ran : Ends (request env w q args) h v t) :
    Get (IteratorFrom.call env) h w.id (property q) (.object w.id) h.nodes.length
      (.normal (.object (fn q)),h) ∧
    Ends (IteratorWrapper.invoke (hooks env) root w.slot q) h (.normal v) t := by
  rw [relation,Flow.Linear.runs_iff,request_eq] at ran
  rw [IteratorWrapper.invoke_iff]
  exact IteratorFrom.requested ran

end JsProof.JSCert.Registered.FromClient
