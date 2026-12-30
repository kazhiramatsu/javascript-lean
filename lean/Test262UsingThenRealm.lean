import Test262UsingThenRead
import Test262UsingRunSelect
import ObjectResourceSuspend
import Test262Reflexivity

/-!
Ordinary object and lexical operations before the first suspension. The new thenable is a fresh object with a data method and no Promise internal slot. The method is selected by Get, never by Promise instance identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingThen
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourceStack (plain makeFunction load_iff Reads callable hooks)
open LexicalInit (initialized bind reserve access install)
abbrev HeapView := ResourcePromise.World

def built (k : Key) (h : HeapView) : HeapView :=
  let (fn,u) := makeFunction false h
  (u.allocate (plain.put k (.fresh (.object fn)))).2

def initial := ResourceStack.initial .async
def allocated := built (.symbol (ResourceStack.marker .async)) initial
def returned := built (key "then") allocated
def picked : UsingRun.Ticket := ⟨24,23,false⟩
def tail : Resources.Cursor := {todo:=[]}

def before := initialized 0 false .undef []
def entered := reserve 1 true (initialized 0 false (.object picked.receiver) before)

structure Local (mode : Bool) : Prop where
  assign : access mode (bind 0 false []) (.write (.object picked.receiver)) before =
    some (.ok (.object picked.receiver),initialized 0 false (.object picked.receiver) before)
  read : access mode (none :: bind 0 false []) .read entered =
    some (.ok (.object picked.receiver),entered)
  fresh : LexicalInit.lookup 1 entered = some ⟨true,.tdz⟩
  established : install 1 (.object picked.receiver) entered =
    some (initialized 1 true (.object picked.receiver) entered)
  once : install 1 .undef (initialized 1 true (.object picked.receiver) entered) = none

theorem locals (mode : Bool) : Local mode := by
  have once := LexicalInit.once 1 true (.object picked.receiver) .undef
    (initialized 0 false (.object picked.receiver) before)
  exact ⟨LexicalInit.set_let rfl rfl mode _,rfl,rfl,once.1,once.2⟩

def callDisposer (k : Resources.Invocation) (h : HeapView) : Option HeapView :=
  match k with
  | ⟨23,.object 24,[]⟩ => some (built (key "then") h)
  | _ => none

structure Invoked : Prop where
  symbol : Reads .async initial 2 "Symbol" (.object 19)
  keyRead : Reads .async initial 19 "asyncDispose" (.symbol 1)
  entry : UsingRun.Captured (hooks .async) .async picked.receiver allocated picked allocated
  direct : Resources.select (hooks .async) .async (.object picked.receiver) allocated =
    some (.normal (some picked.entry),allocated)
  call : Resources.next {todo:=[picked.entry]} =
    .call ⟨23,.object picked.receiver,[]⟩ false tail
  body : callDisposer picked.call allocated = some returned
  freshReceiver : allocated.node 26 = none
  plainReturn : returned.extra.store.promise 26 = none
  reply : Resources.reply false (.ok (.object 26)) = .awaitValue (.ok (.object 26))
  get : Reads .async returned 26 "then" (.object 25)
  method : callable returned 25 = true

theorem invoked : Invoked := by
  have action : UsingRun.Captured (hooks .async) .async picked.receiver allocated
      picked allocated := UsingRun.captured (by kernel_rfl)
  exact ⟨load_iff.mp (by kernel_rfl),load_iff.mp (by kernel_rfl),action,
    action.selection.2,rfl,rfl,rfl,rfl,rfl,load_iff.mp (by kernel_rfl),rfl⟩

end JsProof.Test262.UsingThen
