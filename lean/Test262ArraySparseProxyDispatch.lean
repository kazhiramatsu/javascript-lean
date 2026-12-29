import Test262ArraySparseProxyLog

/-!
The receiver of Reflect.set is the original Proxy. Re-enter its
descriptor and definition traps on the data path. Both the inner
definition and the outer Set validate the post-trap target.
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

open Properties

def entered (expected : Trap) (h : Memory) (f owner target : Nat) (k : Key) :
    Option Memory := do
  guard (decide (f = expected.id ∧ owner = handler ∧ target = src))
  let .string s := k | none
  return mark h expected.label s

def readTrap (h : Memory) (f owner target : Nat) (k : Key) (v : V) :
    Option (Outcome State V) := do
  let t ← entered .read h f owner target k
  guard (decide (v = .object proxy))
  Objects.get invoke t target k v t.nodes.length

def ownTrap (h : Memory) (f owner target : Nat) (k : Key) :
    Option (Outcome State Proxies.Report) := do
  let t ← entered .report h f owner target k
  let o ← t.node target
  return (.normal (match o.own k with | some d => .full d | none => .missing),t)

def defineTrap (h : Memory) (f owner target : Nat) (k : Key) (d : Fields) :
    Option (Outcome State Bool) := do
  let t ← entered .define h f owner target k
  Integrity.ordinary.define t target k d

def base : Proxies.Hooks State :=
  {Proxies.inert with
    link := link
    lookup := lookup
    read := fun h f owner i k r => (readTrap h f owner i k r).getD (.typeError,h)
    own := fun h f owner i k => (ownTrap h f owner i k).getD (.typeError,h)}

def definitions : Integrity.Proxy.Hooks State where
  base := base
  define := fun h f owner i k d => (defineTrap h f owner i k d).getD (.typeError,h)
  prevent := fun h _ _ _ => (.typeError,h)
  extensible := fun h _ _ _ => (.typeError,h)

def setTrap (h : Memory) (f owner target : Nat) (k : Key) (v receiver : V) :
    Option (Outcome State Bool) := do
  let t ← entered .write h f owner target k
  let .object r := receiver | none
  guard (decide (r = proxy))
  Proxies.ReflectWrite.reflect definitions invoke t target k v r

def hooks : Proxies.Hooks State :=
  {base with write := fun h f owner i k v r => (setTrap h f owner i k v r).getD (.typeError,h)}

def edit : ArrayEdit.Ops State :=
  {ArraySparseExit.direct with
    base := {ArraySparseExit.direct.base with
      get := fun h i k => Proxies.get hooks invoke h i k (.object i)
      has := Proxies.Presence.run (inspect false)}
    put := fun h i k v => (Proxies.set hooks invoke h i k v (.object i)).map enforce
    erase := fun h i k => (Proxies.Removal.run (inspect true) h i k).map enforce}

theorem receiver (h : Memory) (s : Text) (v : V) :
    setTrap h Trap.write.id handler src (.string s) v (.object proxy) =
      Proxies.ReflectWrite.reflect definitions invoke (mark h Trap.write.label s) src
        (.string s) v proxy := rfl

theorem reads (h : Memory) (s : Text) :
    let t := mark h Trap.read.label s
    readTrap h Trap.read.id handler src (.string s) (.object proxy) =
      Objects.get invoke t src (.string s) (.object proxy) t.nodes.length := rfl

theorem defined (h : Memory) (s : Text) (fields : Fields) :
    defineTrap h Trap.define.id handler src (.string s) fields =
      Integrity.ordinary.define (mark h Trap.define.label s) src (.string s) fields := rfl

end JsProof.Test262.ArraySparseProxy
