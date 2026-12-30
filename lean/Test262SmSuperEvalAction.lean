import Test262SmSuperEvalPair
import Test262SmSuperUpdateLaw

/-!
Track all four own fields through resetting, selecting the inherited accessor and postfix increment. Ordinary access would instead reach each throwing override.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperEval
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)
open SmSuperAccess (constant hooks)
open SmSuperDelete (Finds receiver enter stack)
open Objects.Iteration
open SmSuperHome (Creates creates putMethod)
open SmSuperDelete (ctor superCall method same endCheck)
open SmSuperDispatch (number)

namespace Drive
def recv : V := .object 23
def owner : Scope := ⟨13,23,true⟩
def shape (n : Nat) (m g s : Bool) : Object :=
  (((fresh.put (key "_prop") (.fresh (num n))).put (key "methodCalled") (.fresh (flag m))).put
      (key "setterCalled") (.fresh (flag s))).put (key "getterCalled") (.fresh (flag g))

def cleared (xs) := held (shape 0 false false false) xs
def marked (xs) := held (shape 0 true false false) xs
def read (xs) := held (shape 0 true true false) xs
def last (xs) := held (shape 1 true true true) xs

def write (h : Store) (name : String) (v : V) : Option Store := do
  let (.normal true,t) ← Objects.set deny h 23 (key name) v recv 6 | none
  pure t

def reset (h : Store) : Option Store := do
  let h ← write h "_prop" (num 0)
  let h ← write h "methodCalled" (flag false)
  let h ← write h "setterCalled" (flag false)
  write h "getterCalled" (flag false)

theorem initial_reset : reset initial = some (cleared []) := rfl

theorem next_reset (xs) : reset (last xs) = some (cleared xs) := rfl

def invokeGet (h : Store) : Option (Outcome Unit V) := do
  let t ← write h "getterCalled" (flag true)
  Objects.get deny t 23 (key "_prop") recv 4

def invokeSet (v : V) (h : Store) : Option (Outcome Unit V) := do
  let t ← write h "setterCalled" (flag true)
  let u ← write t "_prop" v
  pure (.normal .undef,u)

def calls (p : Exercise) : Calls Unit := fun f self args h =>
  match f,self,args with
  | 11,.object 23,[] => (invokeGet h).getD (.typeError,h)
  | 12,.object 23,[v] => (invokeSet v h).getD (.typeError,h)
  | 16,_,[] => (.throwValue (text p.failG),h)
  | 17,_,[_] => (.throwValue (text p.failS),h)
  | _,_,_ => (.typeError,h)

def ops (p : Exercise) : Hooks Unit := {hooks with calls := calls p}
def update (p : Exercise) (scope : Scope) :=
  SuperRef.update (ops p) true scope.home (constant (.object scope.self))
    (constant (str "prop")) SmSuperUpdate.arithmetic SmSuperUpdate.sum

def post : Update.Operation := ⟨.inc,.after⟩
structure Changed (p : Exercise) (xs : List Object) : Prop where
  ordinaryRead : Get (calls p) (marked xs) 23 (key "prop") recv 2 (.throwValue (text p.failG),marked xs)
  ordinaryWrite : Objects.set (calls p) (read xs) 23 (key "prop") (num 1) recv 2 =
    some (.throwValue (text p.failS),read xs)
  get : Get (calls p) (marked xs) 8 (key "prop") recv 1 (.normal (num 0),read xs)
  getter : invokeGet (marked xs) = some (.normal (num 0),read xs)
  set : Objects.set (calls p) (read xs) 8 (key "prop") (num 1) recv 1 = some (.normal true,last xs)
  setter : invokeSet (num 1) (read xs) = some (.normal .undef,last xs)
  operation : Update.Executes (update p owner) post (marked xs) (.normal (num 0),last xs)

theorem changed (p : Exercise) (xs) : Changed p xs :=
  ⟨get_iff.mpr rfl,rfl,get_iff.mpr rfl,rfl,rfl,rfl,
    Update.normal_iff.mpr ⟨SmSuperHome.raw 8 "prop" recv,marked xs,SmSuperHome.location 8 "prop" recv,
      num 0,read xs,num 0,read xs,num 1,rfl,rfl,Objects.Compound.convert_iff.mp rfl,
      (by decide +kernel : Update.adjust SmSuperUpdate.sum .inc (num 0) = some (num 1)),rfl,rfl⟩⟩

end Drive

end JsProof.Test262.SmSuperEval
