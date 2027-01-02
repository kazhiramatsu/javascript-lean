import FlowGlobalTopDelete

/-!
The function exists only in the strict declaration environment.
Slot reservation, initialization, selection and restoration precede
the second failing outer read. Both ReferenceErrors and the intervening
function use distinct placeholder identities in this projection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalTopComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Heap Object Key ObjectId Calls)
open Objects.TopLevel (varProperty)
open GlobalTop (Store V context blank fixed absent global namedX)
open Directive (key number)
open FunctionNewComposition (read read_iff put put_iff)
open WithEvalComposition (resolve resolve_eq access access_eq)
variable {S : Type} {w u : Heap S} {i : ObjectId} {k : Key} {v : V}
  {strict : Bool} {mode : Option Bool} {p : Script} {h t : Store} {n : Nat}

open GlobalTop (afterBlock afterBefore Region)
open Objects.TopLevel (Env)
open EvalBaseComposition (fresh fresh_eq)

def unresolved (x : String) : Code Store V :=
  let c := context true x absent
  (resolve c [.object 0 false]).bind fun
  | .normal none => (access c none).bind fun
    | .throwValue err => .done err
    | _ => .blocked "expected ReferenceError"
  | _ => .blocked "name unexpectedly resolved"

theorem unresolved_eq {x} (ok : GlobalTop.missing true x h) :
    effect (unresolved x) h =
      some (.object h.nodes.length,{h with nodes := h.nodes ++ [{}]}) := by
  rw [unresolved,sequence,resolve_eq,ok.1]
  dsimp only [Bind.bind,Option.bind]
  rw [sequence,access_eq,ok.2];rfl

def localScope (k : Key) (fn : V) : Code Env Unit :=
  .read fun e => fetch (e.declare (.script true) k .mutable) fun reserved =>
    .write reserved <| .read fun before =>
      fetch (before.initialize k fn) fun ready => .write ready (.done ())

theorem scoped_eq (e k fn) :
    (store (localScope k fn) e).map (fun inner => (inner,e)) = GlobalTop.scope e k fn := by
  rw [localScope,store_read,store_fetch,GlobalTop.scope]
  cases e.declare (.script true) k .mutable with
  | none => rfl
  | some reserved =>
    dsimp only [Bind.bind,Option.bind]
    rw [store_write,store_read,store_fetch]
    cases reserved.initialize k fn <;> rfl

def select : Region → Code Env Unit
  | .block => .done ()
  | .branch d =>
    let item : Completions.Flow.Clause String := (if d then none else some (.num 1),"f")
    match Completions.Flow.chooseCases (.num 1) [item] with
    | [(_,"f")] => .done ()
    | _ => .blocked "unreached declaration"

def localBody (zone : Region) (fn : V) : Code Env Unit :=
  (localScope (key "f") fn).bind fun _ =>
    .read fun inside => fetch (inside.read (.script true) (key "f")) fun v =>
      require (v = fn) (select zone)

theorem local_ok {e inside fn} (zone : Region)
    (created : GlobalTop.scope e (key "f") fn = some (inside,e))
    (seen : inside.read (.script true) (key "f") = some fn) :
    store (localBody zone fn) e = some inside := by
  rw [←scoped_eq] at created
  cases ready : store (localScope (key "f") fn) e with
  | none => rw [ready] at created;cases created
  | some inner =>
    rw [ready] at created;cases created
    rw [localBody,store_prefix ready,store_read,seen,fetch,require,ite_eq_left rfl]
    cases zone with
    | block => rfl
    | branch d => cases d <;> rfl

def scopedBody (zone : Region) : Code Store Unit :=
  (unresolved "f").bind fun prior =>
    (fresh {}).bind fun fn =>
      .read fun h => fetch (h.node 0) fun globalObject =>
        (isolate ⟨globalObject,[]⟩ (localBody zone (.object fn))).bind fun _ =>
          (unresolved "f").bind fun after =>
            require (prior ≠ after ∧ prior ≠ .object fn ∧ after ≠ .object fn) (.done ())

def final : Store := {afterBlock with nodes := afterBlock.nodes ++ [{}]}

theorem scoped_run (zone : Region) : store (scopedBody zone) blank = some final := by
  obtain ⟨first,_,_,⟨inside,created,seen,_⟩,second⟩ := GlobalTop.strictBlock zone
  have allocated : effect (fresh {}) afterBefore = some (2,afterBlock) := rfl
  have initial : effect (unresolved "f") blank = some (.object 1,afterBefore) := unresolved_eq first
  have ok : store (localBody zone (.object 2)) ⟨{},[]⟩ = some inside :=
    local_ok zone created seen
  rw [scopedBody,store_continue initial,store_continue allocated,store_read,
    show afterBlock.node 0 = some {} from rfl,fetch,store_bind,isolate_eq,store_effect,ok]
  dsimp only [Option.map,Bind.bind,Option.bind]
  rw [store_continue (unresolved_eq second),require,ite_eq_left (by decide)]
  rfl

end JsProof.Test262.GlobalTopComposition
