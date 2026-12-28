import Test262ArrayHas
import Test262Reflexivity

/-!
Full-window searches through a restricted proxy and invariant controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHas
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (plain literal)
open IteratorCells.Read (binding value declaration)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned)
open ArrayPrepare.Read (small)
open ArraySearch (Method Request Query Trail Visits Searches)
open Proxies (Link)
open Iteration
open ArrayHost (methodName methodRef)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ArrayHas.lexAll
#print axioms JsProof.Test262.ArrayHas.parse
#print axioms JsProof.Test262.ArrayHas.verify
#print axioms JsProof.Test262.ArrayHas.attached
#print axioms JsProof.Test262.ArrayHas.separate
#print axioms JsProof.Test262.ArrayHas.has_call
#print axioms JsProof.Test262.ArrayHas.direct_trap
#print axioms JsProof.Test262.ArrayHas.member_miss
#print axioms JsProof.Test262.ArrayHas.asked
#print axioms JsProof.Test262.ArrayHas.shrink
#print axioms JsProof.Test262.ArrayHas.own_read
#print axioms JsProof.Test262.ArrayHas.conversion
#print axioms JsProof.Test262.ArrayHas.forbidden
#print axioms JsProof.Test262.ArrayHas.only_has
#print axioms JsProof.Test262.ArrayHas.no_final_miss
#print axioms JsProof.Test262.ArrayHas.visits
#print axioms JsProof.Test262.ArrayHas.Trace.events
#print axioms JsProof.Test262.ArrayHas.initial_length
#print axioms JsProof.Test262.ArrayHas.captured
#print axioms JsProof.Test262.ArrayHas.traced
#print axioms JsProof.Test262.ArrayHas.complete
#print axioms JsProof.Test262.ArrayHas.fully_scanned
#print axioms JsProof.Test262.ArrayHas.sound
#print axioms JsProof.Test262.ArrayHas.passBoth

def sample (s : String) (helper : Bool) :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify helper)
  | _ => false

theorem clear_first : sample "var array=['X',4,false,7];Object.setPrototypeOf(array,new Proxy(Array.prototype,allowProxyTraps({has:function(t,pk){return pk in t;}})));var fromIndex={valueOf:function(){array.length=0;return -9;}};Array.prototype.indexOf.call(array,'X',fromIndex);" true = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayHas.clear_first

theorem descending : sample "var array=[true,'X'];Object.setPrototypeOf(array,new Proxy(Array.prototype,allowProxyTraps({has:function(t,pk){return pk in t;}})));var fromIndex={valueOf:function(){array.length=0;return 9;}};Array.prototype.lastIndexOf.call(array,'X',fromIndex);" true = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayHas.descending

theorem reject_helper : sample "var array=[true,'X'];Object.setPrototypeOf(array,new Proxy(Array.prototype,allowProxyTraps({has:function(t,pk){return pk in t;}})));var fromIndex={valueOf:function(){array.length=0;return 9;}};Array.prototype.lastIndexOf.call(array,'X',fromIndex);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayHas.reject_helper

theorem require_whole_window : sample "var array=[true,'X'];Object.setPrototypeOf(array,new Proxy(Array.prototype,allowProxyTraps({has:function(t,pk){return pk in t;}})));var fromIndex={valueOf:function(){array.length=0;return 0;}};Array.prototype.lastIndexOf.call(array,'X',fromIndex);" true = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayHas.require_whole_window

theorem reject_missing_write : sample "var array=['X',4,false,7];Object.setPrototypeOf(array,new Proxy(Array.prototype,allowProxyTraps({has:function(t,pk){return pk in t;}})));var fromIndex={valueOf:function(){return -9;}};Array.prototype.indexOf.call(array,'X',fromIndex);" true = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayHas.reject_missing_write

theorem reject_other_get : sample "var array=['X',4,false,7];Object.setPrototypeOf(array,new Proxy(Array.prototype,allowProxyTraps({get:function(t,pk){return pk in t;}})));var fromIndex={valueOf:function(){array.length=0;return -9;}};Array.prototype.indexOf.call(array,'X',fromIndex);" true = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayHas.reject_other_get

theorem reject_swapped : sample "var array=[true,'X'];Object.setPrototypeOf(array,new Proxy(Array.prototype,allowProxyTraps({has:function(t,pk){return t in pk;}})));var fromIndex={valueOf:function(){array.length=0;return 9;}};Array.prototype.lastIndexOf.call(array,'X',fromIndex);" true = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayHas.reject_swapped

theorem reject_lines : sample "var array=[true,'X'];Object.setPrototypeOf(array,new Proxy(Array.prototype,allowProxyTraps({has:function(t,pk){return\npk in t;}})));var fromIndex={valueOf:function(){array.length=0;return 9;}};Array.prototype.lastIndexOf.call(array,'X',fromIndex);" true = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayHas.reject_lines

#print axioms JsProof.Objects.Proxies.Presence.direct_iff
#print axioms JsProof.Objects.Proxies.Presence.settle_iff
#print axioms JsProof.Objects.Proxies.Presence.route_iff
#print axioms JsProof.Objects.Proxies.Presence.run_iff
#print axioms JsProof.Objects.Proxies.Presence.revoked
#print axioms JsProof.Objects.Proxies.Presence.forwarding
#print axioms JsProof.Objects.Proxies.Presence.called
#print axioms JsProof.Objects.Proxies.Presence.yes
#print axioms JsProof.Objects.Proxies.Presence.hide
#print axioms JsProof.Objects.Proxies.Presence.violated
#print axioms JsProof.Objects.Proxies.Presence.after_trap
#print axioms JsProof.Objects.Prototypes.attached

def targets : Heap Unit := ⟨[{}, {}, {}, {}],()⟩

def freeze : Heap Unit :=
  targets.setNode 0 (Object.put {} (key "item") (.data (flag true) false false false))

def badTrap : Proxies.Presence.Hooks Unit where
  link _ i := if i = 1 then .live 0 2 else .ordinary
  method h _ := some (.normal (some 3),h)
  call _ _ _ _ := some (.normal (flag false),freeze)

theorem added_during_call :
    Proxies.Presence.run badTrap targets 1 (key "item") = some (.typeError,freeze) := by
  kernel_rfl
#print axioms JsProof.Test262.ArrayHas.added_during_call

theorem absent_after_call :
    Proxies.Presence.run badTrap targets 1 (key "other") = some (.normal false,freeze) := by
  kernel_rfl
#print axioms JsProof.Test262.ArrayHas.absent_after_call
end JsProof.Test262.ArrayHas
