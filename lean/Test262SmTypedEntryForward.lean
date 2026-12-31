import Test262SmTypedEntryTrace
import ObjectReflectConstruct

/-!
The shared helper's first operation is Reflect.construct on its unshared concrete constructor. Collect its actual rest array and pass the same target, argument list and newTarget. An abrupt exit bypasses all remaining wrapper work.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedEntry
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open SmIntrinsicError (Checked Ready next)
open Values (Number Datum)
open TypedArrayStates (target targetId bufferId)
open TypedArraySetup (Request)
open TypedArrays (Capacity)
open TypedArrayFamily (projection address)
open TypedArrayStates (Layout callbackId)
open TypedArrays (Element)
open SmTypedLoop (Visits)
open Objects.Iteration
open TryCatch (World)

open SmTypedShell (Ctor Group roster)
open TypedArrays.ObjectInput (Constructs evaluate)
open TypedArrays.Static (End)


open FunctionDispatch.Effects (Collected collected_iff)
def lookup : ArraySearch.Ops State where
  box _ _ := none
  get h i k := Objects.get call h i k (.object i) h.nodes.length
  has _ _ _ := none
  convert h x := match x with
    | .primitive (.number v) => some (.normal (ArraySearch.truncate v),h)
    | _ => none

def enabled (_ : Memory) (id : ObjectId) := decide (id = 10)
def args (explicit : Bool) : List V := [.object (request explicit).arg]
def unwrap (out : End State) : Option (Outcome State ObjectId) :=
  match out.status with
  | .typeError => pure (.typeError,out.heap)
  | .throwValue x => pure (.throwValue x,out.heap)
  | .normal (.object id) => pure (.normal id,out.heap)
  | _ => none

def build (e : Element) : BoundForward.Build State := fun h target argv newTarget => do
  guard (target = 10 ∧ newTarget = target)
  let [.object i] := argv | none
  unwrap (← evaluate numbers e ⟨target,i,symbol⟩ 12 h)

def delegated (e : Element) (h : Memory) :=
  Reflection.Construct.run enabled lookup 1 (build e) h (.object 10) (.object 8) none

def native (e : Element) (explicit : Bool) (h : Memory) :=
  (build e h 10 (args explicit) 10).map (Outcome.map Value.object)

-- Any remaining wrapper code, including allocation and copying.
abbrev Resume := V → Memory → Option (Outcome State V)
def route (c : Ctor) (z : Int) (explicit : Bool) (rest : Resume) :=
  let h := begin c z explicit
  if c.shared then Outcome.after (delegated c.element h) rest
  else native c.element explicit h

theorem forwarded {c : Ctor} (shared : c.shared = true) (z : Int) (explicit : Bool) :
    let h := begin c z explicit
    Collected lookup h 8 1 (args explicit) h ∧
    delegated c.element h = native c.element explicit h := by
  intro h
  have collected : Collected lookup h 8 1 (args explicit) h := by
    apply collected_iff.mp
    unfold h begin
    rw [shared]
    cases explicit <;> rfl
  exact ⟨collected,Reflection.Construct.collected (i:=10) (n:=10) rfl collected (build _)⟩

theorem Failed.dispatch {c z explicit t} (ok : Failed c z explicit t) (rest : Resume) :
    route c z explicit rest = some (.typeError,t) := by
  have bad := ok.bounded
  unfold run at bad
  have base : native c.element explicit (begin c z explicit) = some (.typeError,t) := by
    change ((evaluate numbers c.element (request explicit) 12 (begin c z explicit)).bind unwrap).map
        (Outcome.map Value.object) = some (.typeError,t)
    rw [bad]
    rfl
  unfold route
  dsimp only
  split
  · rename_i shared
    rw [(forwarded shared z explicit).2,base]
    rfl
  · exact base

end JsProof.Test262.SmTypedEntry
