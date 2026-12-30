import Test262IdentifierReadProperty
import Test262GlobalTopBase
import Test262GeneratorMetaRealm

/-!
An unresolvable identifier creates an error with the current realm's ReferenceError prototype. Its abrupt completion bypasses any remaining statements in the try block. The caught value resolves in the inner frame and passes the ordinary prototype test.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.IdentifierRead
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take)
open Directive (key number textMessage)
open TopLevel (Env varProperty)
open TopLevel (find)
open NumericGlobals (Store Local)
open Compound.Env (Record)

def proto (i : Nat) : Object := {prototype := some i}
def ctor := key "ReferenceError"
def name := key "z"
def refCtor := GeneratorMeta.fn 6 "ReferenceError" 1 [GeneratorMeta.link 4 false]
def errCtor := GeneratorMeta.fn 2 "Error" 1 [GeneratorMeta.link 3 false]
def intrinsics : Heap Unit :=
  ⟨[global.put ctor (.data (.object 5) true false true),{},GeneratorMeta.fn 1 "" 0,
      proto 1, proto 3, refCtor, errCtor],()⟩
def createdError := intrinsics.allocate (proto 4)
def errorValue := Objects.Value.object createdError.1
def thrown := createdError.2
def world : GeneratorMeta.World :=
  ⟨.plain,thrown,[(5,.ctor),(6,.ctor),(7,.plain)],[],1⟩

def ref (strict : Bool) (s : String) : Compound.Env.Context Unit :=
  {GlobalTop.context strict s GlobalTop.absent with
    referenceError := fun h =>
      let (i,t) := h.allocate (proto 4)
      (.object i,t)
    load := fun _ i => if i = 1 ∧ s = "e" then some errorValue else none}

def root := Record.object 0 false
def bare (c : Compound.Env.Context Unit) (h : Heap Unit) :=
  Compound.chain (Compound.Env.resolve c h [root]) fun r t =>
    Compound.Env.read c t r

def body (strict : Bool) (next : V → Heap Unit → Option (Outcome Unit V)) :=
  Compound.chain (get GlobalTop.absent intrinsics 0 name receiver 7) fun _ h =>
    Compound.chain (bare (ref strict "z") h) fun pair t => next pair.2 t

def Caught (strict : Bool) :=
  let c := ref strict "z"
  let env := [Record.frame 1,root]
  let ce := ref strict "e"
  let cr := ref strict "ReferenceError"
  Missing c intrinsics 0 ∧ intrinsics.node 7 = none ∧
  bare c intrinsics = some (.throwValue errorValue,thrown) ∧
  (∀ next, body strict next = some (.throwValue errorValue,thrown)) ∧
  Compound.Env.Resolves ce thrown env (.normal (some (.frame 1)),thrown) ∧
  Compound.Env.read ce thrown (some (.frame 1)) = some (.normal (.frame 1,errorValue),thrown) ∧
  Compound.Env.Resolves cr thrown env (.normal (some root),thrown) ∧
  Compound.Env.read cr thrown (some root) = some (.normal (root,.object 5),thrown) ∧
  Get GlobalTop.absent thrown 5 (key "prototype") (.object 5) 8 (.normal (.object 4),thrown) ∧
  thrown.node 7 = some (proto 4) ∧
  world.instanceTest errorValue 5 = some true ∧
  Compound.Env.Resolves c thrown [root] (.normal none,thrown)

theorem caught (strict : Bool) : Caught strict :=
  ⟨missing rfl,rfl,rfl,fun _ => rfl,Compound.Env.resolve_iff.mp rfl,rfl,
    Compound.Env.resolve_iff.mp rfl,rfl,get_iff.mpr rfl,rfl,rfl,Compound.Env.resolve_iff.mp rfl⟩

end JsProof.Test262.IdentifierRead
