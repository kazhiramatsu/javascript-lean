import Test262SmArrayTargetCreate

/-!
When both traps are absent, [[Construct]] preserves newTarget and [[Get]] preserves the receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmArrayTarget
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open SmSuperDispatch (number)

open SmTargetCall (target same loopHead counter Rounds)
open CallTarget (Frame getNewTarget)

open Proxies
open GeneratorMeta (fn hidden link)
open Assign (lengthKey indexKey)


def handler : Object := {prototype:=some 0}
def heap := ((start.allocate handler).2.allocate {}).2

def links : Forward.Links Unit := fun _ i =>
  if i = 11 then .live 8 10 else .ordinary

def method (name : String) := Forward.ordinaryLookup deny (fun _ _ => false) (key name)

def query : Forward.Queries Unit where
  links := links
  readMethod := method "get"
  hasMethod _ _ := none
  accessors := deny
  trap _ _ _ _ := none

def read : Lookup := fun h nt => Forward.read query (key "prototype") (.object nt) 2 h nt

def machine : Forward.Machine Unit where
  links := links
  getApply _ _ := none
  getConstruct := method "construct"
  call _ _ _ _ := none
  build := create read
  trap _ _ _ _ := none
  arrayPrototype := 4

structure Installed (h : Store) : Prop where
  array : h.node 8 = some builtin
  owner : h.node 10 = some handler
  proxy : h.node 11 = some {}
  live : links h 11 = .live 8 10
  plain : links h 8 = .ordinary
  construct : machine.getConstruct h 10 = some (.normal none,h)
  getter : query.readMethod h 10 = some (.normal none,h)

theorem installed : Installed heap := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem forwarded {h : Store} (ok : Installed h) (xs : List V) (nt : Nat) :
    Forward.construct machine 2 h 11 xs nt = create read h 8 xs nt := by
  rw [Forward.forward_construct (target:=8) (owner:=10) (t:=h) ok.live ok.construct]
  exact Forward.only_ordinary ok.plain

theorem delegated {h : Store} (ok : Installed h) :
    read h 11 = some (.normal (.object 4),h) ↔
      Get deny h 8 (key "prototype") (.object 11) h.nodes.length (.normal (.object 4),h) := by
  unfold read
  rw [Forward.get_forwards (target:=8) (owner:=10) (t:=h) ok.live ok.getter]
  exact Forward.read_base ok.plain

theorem underlying :
    Get deny heap 8 (key "prototype") (.object 11) heap.nodes.length (.normal (.object 4),heap) :=
  get_iff.mpr rfl

theorem proxy_read : read heap 11 = some (.normal (.object 4),heap) :=
  (delegated installed).mpr underlying

-- Distinguish forwarding from replacing newTarget by the Array constructor.
-- The alternate function has its own prototype, different from Array.prototype.
def alternate := ((heap.allocate (fn 1 "Alternate" 0 [link 13 true])).2.allocate
    { prototype := some 0 }).2

theorem alternate_read : Installed alternate ∧
    read alternate 12 = some (.normal (.object 13),alternate) ∧
    read alternate 8 = some (.normal (.object 4),alternate) :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

end JsProof.Test262.SmArrayTarget
