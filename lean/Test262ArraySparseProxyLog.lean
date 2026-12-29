import Test262ArraySparseProxyRead
import Test262ArraySparseExitObserve
import ObjectProxyReflectWrite
import ObjectProxyDelete

/-!
Only string keys reach the trap templates. Treat the dense private
journal as its reversed list of entries. No getters, proxy or writes to
a numeric or length slot on the journal are permitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySparseProxy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises same finish)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open ArrayReserve (Size)
open ArraySparseExit (State Memory src handler proxy invoke plain trapStart enforce)

open Proxies

def Trap.id : Trap → Nat
  | .report => trapStart
  | .define => trapStart+1
  | .presence => trapStart+2
  | .read => trapStart+3
  | .write => trapStart+4
  | .remove => trapStart+5

def all : List Trap := [.report,.define,.presence,.read,.write,.remove]

def table : Object :=
  {plain with properties := all.map fun t => (key t.name,.fresh (.object t.id))}

def Program.initial (p : Program) (n : Number) :=
  ArraySparseExit.realm p.setup n proxy table (List.replicate all.length plain)

theorem installed (p : Program) (n : Number) (x : Trap) :
    ArraySparseExit.Reads (p.initial n) handler (key x.name) (.object x.id) := by
  have own : table.own (key x.name) = some (.fresh (.object x.id)) := by
    cases x <;> kernel_rfl
  exact ⟨_,.own (o:=table) rfl own,.data⟩

def mark (h : Memory) (label : String) (s : Text) :=
  {h with extra := {h.extra with log := (ascii label ++ s)::h.extra.log}}

theorem pushed (h : Memory) (label : String) (s : Text) :
    (mark h label s).extra.log.reverse = h.extra.log.reverse ++ [ascii label ++ s] ∧
    (mark h label s).nodes = h.nodes ∧ (mark h label s).extra.receiver = h.extra.receiver ∧
    (mark h label s).extra.raised = h.extra.raised := by
  refine ⟨?_,rfl,rfl,rfl⟩
  exact List.reverse_cons

def link (_ : Memory) (i : Nat) : Link :=
  if i = proxy then .live src handler else .ordinary

def resolve (h : Memory) (owner : Nat) (x : Trap) : Option (Outcome State (Option Nat)) := do
  guard (decide (owner = handler))
  let (.normal (.object f),t) ← Objects.get invoke h owner (key x.name) (.object owner)
    h.nodes.length | none
  guard (decide (f = x.id))
  return (.normal (some f),t)

def lookup (h : Memory) (owner : Nat) (method : Proxies.Method) : Outcome State (Option Nat) :=
  let request := match method with
    | .read => some Trap.read
    | .write => some .write
    | .own => some .report
    | .define => some .define
    | _ => none
  (request.bind (resolve h owner)).getD (.typeError,h)

def present (erase : Bool) (h : Memory) (f : Nat) (self : V) (args : List V) :
    Option (Outcome State V) := do
  let [.object i,.primitive (.text s)] := args | none
  let trap := if erase then Trap.remove else Trap.presence
  guard (decide (f = trap.id ∧ i = src ∧ self = .object handler))
  let t := mark h trap.label s
  let result ← if erase then Deletion.remove t i (.string s) else Presence.direct t i (.string s)
  return result.map flag

def inspect (erase : Bool) : Presence.Hooks State where
  link := link
  method := fun h owner => resolve h owner (if erase then .remove else .presence)
  call := present erase

theorem present_result {h : Memory} {key : Text} {v : Bool}
    (found : Presence.direct (mark h Trap.presence.label key) src (.string key) =
      some (.normal v,mark h Trap.presence.label key)) :
    present false h Trap.presence.id (.object handler) [.object src,.primitive (.text key)] =
      some (.normal (flag v),mark h Trap.presence.label key) := by
  change (Presence.direct (mark h Trap.presence.label key) src (.string key)).bind (fun a => some (a.map flag)) = _
  rw [found]
  rfl

end JsProof.Test262.ArraySparseProxy
