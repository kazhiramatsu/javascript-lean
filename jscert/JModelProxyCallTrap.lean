import JModelProxyCallSlot

/-! Apply passes the original receiver in slot one. Construct puts
the fresh argument array there and places newTarget in slot two.
Neither path calls the target in place of the selected trap. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyCaller
open Objects (Heap ObjectId Key Outcome)
open Objects.Proxies.Forward (Machine Arguments listSite arguments)
open Objects.BoundForward (Call Build)
open Flow (Runs)
open Flow.Linear (machine effect runs_iff sequence effect_of_implements)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain lift atomic)
open ProxyTransit (V Code named Select Selects Caller through through_iff Traps)
open ProxyCommit (Stage stage EndpointAt)
variable {S A : Type} {h u t : Heap S} {i f owner target nt : ObjectId}
  {args : List V} {self : V} {m : Machine S} {sel : Select S}
variable {body : Caller S}
open Objects.Proxies.Forward (applyTrap constructTrap)

def onApply (proto : ObjectId) (fn : Caller S) (self : V) (args : List V) :
    ProxyTransit.Trap S V := fun f owner target =>
  produce proto args fun id => fn f (.object owner) [.object target,self,.object id]

def onNew (proto : ObjectId) (fn : Caller S) (args : List V) (nt : ObjectId) :
    ProxyTransit.Trap S ObjectId := fun f owner target =>
  produce proto args fun id =>
    next (fn f (.object owner) [.object target,.object id,.object nt]) object

theorem applies (ok : Performs body m.trap) (self args) :
    Traps (onApply m.arrayPrototype body self args) (applyTrap m self args) := by
  intro f owner target h out t
  dsimp only [onApply,produce,applyTrap]
  by_cases bound : args.length ≤ Objects.Arrays.maxLength
  · rw [ite_eq_left bound,Runs.read_iff,Runs.write_iff,guard,ite_eq_left bound]
    exact ok f (.object owner)
      [.object target,self,.object (listSite h m.arrayPrototype args).1]
  · rw [ite_eq_right bound,guard,ite_eq_right bound]
    exact Implements.blocked _

theorem builds (ok : Performs body m.trap) (args nt) :
    Traps (onNew m.arrayPrototype body args nt) (constructTrap m args nt) := by
  intro f owner target h out t
  dsimp only [onNew,produce,constructTrap]
  by_cases bound : args.length ≤ Objects.Arrays.maxLength
  · rw [ite_eq_left bound,Runs.read_iff,Runs.write_iff,guard,ite_eq_left bound]
    exact chain (ok f (.object owner)
      [.object target,.object (listSite h m.arrayPrototype args).1,.object nt]) object_iff
  · rw [ite_eq_right bound,guard,ite_eq_right bound]
    exact Implements.blocked _

def call (m : Machine S) (sel : Select S) (body : Caller S) (self : V)
    (args : List V) (fuel i : Nat) : Code S V :=
  through m.links sel (fun j => handle m.call j self args)
    (onApply m.arrayPrototype body self args) fuel i

def construct (m : Machine S) (sel : Select S) (body : Caller S) (args : List V)
    (nt : ObjectId) (fuel i : Nat) : Code S ObjectId :=
  through m.links sel (fun j => lift (fun h => m.build h j args nt))
    (onNew m.arrayPrototype body args nt) fuel i

theorem call_iff (found : Selects sel m.getApply) (ok : Performs body m.trap)
    (self args n i) :
    Implements machine (call m sel body self args n i)
      (fun h => Objects.Proxies.Forward.call m n h i self args) :=
  through_iff (plain:=fun h j => m.call h j self args) found
    (fun j => handles m.call j self args) (applies ok self args) _ _ _

theorem construct_iff (found : Selects sel m.getConstruct) (ok : Performs body m.trap)
    (args nt n i) :
    Implements machine (construct m sel body args nt n i)
      (fun h => Objects.Proxies.Forward.construct m n h i args nt) :=
  through_iff (plain:=fun h j => m.build h j args nt) found
    (fun _ => atomic _) (builds ok args nt) _ _ _

end JsProof.JSCert.Registered.ProxyCaller
