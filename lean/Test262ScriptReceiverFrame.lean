import Test262SimpleFormal
import Test262EvalResultTransfer
import ObjectGlobalFunction
import ObjectTag

/-!
Resolve the same this binding on a direct eval. Ordinary calls with an absent receiver and ordinary construction choose different bindings. Only the latter stores the observed object and then falls through to the receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ScriptReceiver
open JsProof.Test262.Runtime (Lexeme Tokens)
open JsProof.Values (Text)
open GeneratorMeta (ascii key str num V)
open AsyncFromSync (take finish tight textToken numberToken)
open JsProof.Objects

open FunctionNew (ordinary ordinaryFunction ordinaryPrototype deny)
open TopLevel (Env)
open TopLevel (varProperty)
open GeneratorMeta (hidden fn unpack repack)
open SimpleFormal (Created created)
abbrev Store := Heap Unit

def global : V := .object 4
def current := ascii "this"
def fnKey := key "Function"
def evalKey := key "eval"
def selfKey := key "THIS"
def methodKey := key "toString"
def method := fn 1 "toString" 0

def host := SimpleFormal.host.put fnKey (.data (.object 3) true false true)
def root := FunctionNew.root.put methodKey (.data (.object 6) true false true)
def initial := ((SimpleFormal.initial.setNode 0 root).setNode 4 host).allocate method |>.2

/-- Only a complete expression consisting of this is admitted. -/
def parseThis (src : Text) : Option (EvalResult.Decoded Unit) :=
  if src = current then some (.body false ()) else none

def engine : EvalResult.Engine Unit V :=
  ⟨parseThis,fun direct _ _ v => some (.normal (if direct then v else global),v)⟩

theorem receiver (v : V) (strict direct : Bool) :
    EvalResult.Performs engine true ⟨strict,direct⟩ (str "this") v
      (.normal (if direct then v else global)) v :=
  EvalResult.perform_iff.mp rfl

theorem blocked (v : V) (strict : Bool) :
    EvalResult.perform engine false ⟨strict,true⟩ (str "this") v = none := rfl

def evaluate (h : Store) (strict nested : Bool) (v : V) : Option V := do
  if !nested then return v
  let (.normal (.object 5),_) ← Objects.get deny h 4 evalKey global 1 | none
  let (.normal out,_) ← EvalResult.perform engine true ⟨strict,true⟩ (str "this") v | none
  pure out

def Found (h : Store) :=
  Get deny h 4 evalKey global 1 (.normal (.object 5),h)

theorem resolves {h : Store} (hit : Found h) (strict nested : Bool) (v : V) :
    evaluate h strict nested v = some v := by
  cases nested with
  | false => rfl
  | true =>
    rw [evaluate,get_iff.mp hit]
    rfl

def bare (h : Store) (id : Nat) (strict nested : Bool) : Option V := do
  let some v := (CallTarget.call 4 strict id .absent []).receiver | none
  evaluate h strict nested v

theorem ordinary {h : Store} (found : Found h) (id : Nat) (strict nested : Bool) :
    bare h id strict nested = some (if strict then .undef else global) :=
  resolves found strict nested _

theorem strict_hidden {h : Store} (found : Found h) (id : Nat) (nested : Bool) :
    bare h id true nested ≠ some global := by
  rw [ordinary found]
  intro eq
  cases eq

def assignThis (strict nested : Bool) : FunctionNew.Base.Body Unit := fun id h => do
  let v ← evaluate h strict nested (.object id)
  let (.normal true,t) ← Objects.set deny h id selfKey v (.object id) 3 | none
  pure (.normal .undef,t)

def fresh (p : Nat) := FunctionNew.Base.fresh 0 (.object p)
def born (h : Store) (p : Nat) := (h.allocate (fresh p)).2
def withSelf (h : Store) (p id : Nat) :=
  (born h p).setNode id ((fresh p).put selfKey (.fresh (.object id)))

structure Constructed (strict nested : Bool) (h : Store) (fnId p id : Nat) : Prop where
  lookup : Get deny h fnId (key "prototype") (.object fnId) 1 (.normal (.object p),h)
  freshId : h.node id = none
  alloc : h.allocate (fresh p) = (id,born h p)
  intrinsic : Found (born h p)
  useThis : evaluate (born h p) strict nested (.object id) = some (.object id)
  write : Set deny (born h p) id selfKey (.object id) (.object id) 3
    (.normal true,withSelf h p id)
  result : FunctionNew.Base.Constructed deny (assignThis strict nested) 0 fnId 1 h
    (.normal (.object id),withSelf h p id)

theorem built {strict nested h fnId p id}
    (lookup : Objects.get deny h fnId (key "prototype") (.object fnId) 1 =
      some (.normal (.object p),h))
    (newId : h.node id = none)
    (allocated : h.allocate (fresh p) = (id,born h p))
    (found : Found (born h p))
    (write : Objects.set deny (born h p) id selfKey (.object id) (.object id) 3 =
      some (.normal true,withSelf h p id)) : Constructed strict nested h fnId p id := by
  have eq := resolves found strict nested (.object id)
  refine ⟨get_iff.mpr lookup,newId,allocated,found,eq,set_iff.mpr write,
    .entered (out := (.normal .undef,withSelf h p id)) (get_iff.mpr lookup) allocated ?_⟩
  rw [assignThis,eq]
  exact repack rfl (repack write rfl)

end JsProof.Test262.ScriptReceiver
