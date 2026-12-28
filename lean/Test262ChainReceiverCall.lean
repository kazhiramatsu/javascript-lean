import Test262ChainFlow
import ObjectSuperReference
import Test262ClassDefaultRealm
import ObjectClassConstructor
import ObjectClassDefine
import Test262AsyncActivationFrame
import Test262FunctionNewConstruct

/-!
An ordinary method call and an optional super call share ChainFlow. SuperRef.resolve fixes the base from the home object's parent. The call forwards the original receiver to the invoked function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainReceiver
open GeneratorMeta (V flag num key ascii str)
open Objects (Heap Key Outcome Object ObjectId)
open Objects.Compound (chain Flow chain_iff)
open ValueChoice (nullish)
open Values (Datum Text Number)
open GeneratorMeta (unpack repack)
open Objects (Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open ObjectBox (World State Brand put)
open ChainFlow (Ops run Runs run_iff data call_receiver)
open AssignmentProperty (Layout)

def save (h : World) (called : Bool) (value : V) :=
  put (put h "called" (flag called)) "context" value

theorem saved (h : World) (called : Bool) (value : V) :
    ObjectBox.lookup (save h called value) "called" = some (flag called) ∧
    ObjectBox.lookup (save h called value) "context" = some value ∧
    (save h called value).nodes = h.nodes := ⟨rfl,rfl,rfl⟩

abbrev Handler := World → V → V → Option (Outcome State V)

def ops (f : Handler) : Ops State V Unit where
  read := data
  index h x := some (.normal x,h)
  arguments h _ := some (.normal [],h)
  invoke h target receiver args := if args.isEmpty then f h target receiver else none

def blank (f : Handler) (h : World) (receiver : V) (optional : Bool) :=
  run (ops f) h (.property receiver (str "method") receiver)
    [.next optional (.apply ())]

theorem blank_call {h t : World} {receiver : V} {i : ObjectId}
    (hit : data h receiver (str "method") receiver = some (.normal (.object i),t))
    (f : Handler) (optional : Bool) :
    blank f h receiver optional = f t (.object i) receiver :=
  call_receiver (ops := ops f) (a := ()) (args := []) hit rfl rfl optional

def constant (v : V) (h : World) : Option (Outcome State V) := some (.normal v,h)

def inherited (f : Handler) (home : ObjectId) (receiver : V) (h : World) :=
  chain (Objects.SuperRef.resolve home (constant receiver) (constant (str "method")) h)
    fun ref t => run (ops f) t (.property ref.base ref.name ref.receiver)
      [.next true (.apply ())]

theorem reference {h : World} {home base : ObjectId} {o : Object} (receiver : V)
    (node : h.node home = some o) (parent : o.prototype = some base) :
    Objects.SuperRef.resolve home (constant receiver) (constant (str "method")) h =
      some (.normal ⟨.object base,str "method",receiver⟩,h) := by
  refine Objects.SuperRef.resolved.mpr ⟨h,o,rfl,rfl,node,?_⟩
  rw [parent]
  rfl

theorem inherited_call {h t : World} {home base i : ObjectId} {o : Object} {receiver : V}
    (node : h.node home = some o) (parent : o.prototype = some base)
    (hit : data h (.object base) (str "method") receiver = some (.normal (.object i),t))
    (f : Handler) : inherited f home receiver h = f t (.object i) receiver := by
  rw [inherited,reference receiver node parent]
  exact call_receiver (ops := ops f) (h := h) (t := t) (u := t) (base := .object base)
    (name := str "method") (receiver := receiver) (f := .object i)
    (a := ()) (args := []) hit rfl rfl true

theorem inherited_missing {h : World} {home base : ObjectId} {o : Object} {receiver : V}
    (node : h.node home = some o) (parent : o.prototype = some base)
    (miss : data h (.object base) (str "method") receiver = some (.normal .undef,h))
    (f : Handler) : inherited f home receiver h = some (.normal .undef,h) := by
  rw [inherited,reference receiver node parent]
  exact ChainFlow.skipped (ops := ops f) (p := .property (.object base) (str "method") receiver) miss rfl (.apply ()) rfl

end JsProof.Test262.ChainReceiver
