import Test262SmTypedWalkTrace
import Test262SmTypedAccessorCall

/-!
Project the inherited entries, keys or values method from each constructor prototype. Use the actual name and length data, the symbol alias and Function.prototype.call forwarding for both directions of the realm crossing.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedWalk
open Objects
open Values (Number Datum Text)
open GeneratorMeta (flag key num V unpack repack guarded fn hidden ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open TypedArrayStates (target targetId bufferId)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot)
open FunctionNew (Store deny)
open ByteConversions (Column atIndex)
open SmTypedSeries (cell)
open SmTypedDense (blank)
open SmTypedSet (config live)
open SmTypedShell (Ctor roster)
open SmTypedClone (numeric Each each_iff Accepted Holds record)
open SmTypedAcross (source Fits)
open DataViews (Bytes)
open Objects.Iteration
open TypedArrays.Iter (rows Row Trace)
open TypedIterCore (IterKind)

open TypedIterCore (method)
open TypedArrayFamily (address projection method_read)
open TypedArrayProperties (propertyKey)

def label (k : Indexed.Kind) := (method k).key
def id (k : Indexed.Kind) := (method k).id

def functions (k : Indexed.Kind) : Store :=
  let top := [({} : Objects.Object), fn 0 "" 0 [hidden "call" (.object 2) true],fn 1 "call" 1]
  ⟨top ++ List.replicate (id k - 3) ({} : Objects.Object) ++ [fn 1 (method k).method.name (method k).arity],()⟩

def dispatch :=
  FunctionDispatch.run (S:=Unit) (fun _ i => ({} : TypedArrayBrands.Store).callable (.object i))

def Access (c : Ctor) (k : Indexed.Kind) :=
  let h := projection c.element .prototype (.named (label k))
  let i := address .prototype c.element
  ∀ call : Calls Unit, Get call h i (key (label k)) (.object i) 2 (.normal (.object (id k)),h)

def Alias (c : Ctor) :=
  let h := projection c.element .prototype .iterator
  let i := address .prototype c.element
  ∀ call : Calls Unit, Get call h i (propertyKey .iterator) (.object i) 2
    (.normal (.object (id .value)),h)

theorem selected (c : Ctor) (k : Indexed.Kind) : Access c k := by
  have missing : TypedArrayFamily.field .prototype (.named (label k)) = none := by cases k <;> rfl
  have found : TypedArrayFamily.shared .prototype (.named (label k)) =
      some (.data (.object (id k)) true false true) := by cases k <;> rfl
  exact method_read missing found _

structure Surface (c : Ctor) (k : Indexed.Kind) : Prop where
  here : SmTypedShell.Bound c
  there : TypedArrayIndexRealm.Bound c.element
  lookup : Access c k
  other : Access (peer c) k
  alias : k = .value → Alias c
  native : (functions k).node (id k) = some (fn 1 (label k) 0)
  arity : ∀ call : Calls Unit, Get call (functions k) (id k) Assign.lengthKey
    (.object (id k)) 1 (.normal (num 0),functions k)
  name : ∀ call : Calls Unit, Get call (functions k) (id k) (key "name")
    (.object (id k)) 1 (.normal (GeneratorMeta.str (label k)),functions k)
  indirect : ∀ call : Calls Unit, Get call (functions k) (id k) (key "call")
    (.object (id k)) 2 (.normal (.object 2),functions k)
  preserve : ∀ read invoke x, dispatch read invoke (functions k) x (.call []) (.object (id k)) =
    invoke (functions k) (id k) x []

theorem surface (c : Ctor) (k : Indexed.Kind) : Surface c k := by
  refine ⟨SmTypedShell.bound _,TypedArrayIndexRealm.bound _,selected _ _,selected _ _,?_,?_,?_,?_,?_,?_⟩
  · intro _
    exact method_read (s:=.prototype) (key:=.iterator) (id:=id .value) rfl rfl c.element
  · cases k <;> rfl
  · intro call; cases k <;> exact get_iff.mpr rfl
  · intro call; cases k <;> exact get_iff.mpr rfl
  · intro call; cases k <;> exact get_iff.mpr rfl
  · intro read invoke x;cases k <;> rfl

end JsProof.Test262.SmTypedWalk
