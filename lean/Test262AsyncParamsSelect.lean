import Test262AsyncParamsEnvironment
import ObjectAccess

/-!
A projection to the only observable object keys. Slot 0 is the literal
object, 1 the method-owning object, 2 the class constructor, 3 its
prototype and 4 the function. No accepted body can refer to this.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Test262.AsyncParams
open Objects (Object Descriptor Key)

def prototypeKey := Key.string [112,114,111,116,111,116,121,112,101]
def methodKey := Key.string [109,101,116,104,111,100]
def lengthKey := Key.string [108,101,110,103,116,104]

def functionLength (ps : List Param) :=
  Descriptor.data (.primitive (.number (Values.Number.ofNat (arity ps)))) false false true

def shape (form : Form) (ps : List Param) : Objects.Heap Unit :=
  let method := Descriptor.data (.object 4) true false true
  let ctor : Object := {properties := [(prototypeKey,.data (.object 3) false false false)]}
  let fn : Object := {properties := [(lengthKey,functionLength ps)]}
  match form.place with
  | .objectMethod _ =>
    {nodes := [{},{properties := [(methodKey,.fresh (.object 4))]},{},{},fn],extra := ()}
  | .classMethod _ true =>
    {nodes := [{},{},ctor.put methodKey method,{},fn],extra := ()}
  | .classMethod _ false =>
    {nodes := [{},{},ctor,{properties := [(methodKey,method)]},fn],extra := ()}
  | _ => {nodes := [{},{},{},{},fn],extra := ()}

def access (h : Objects.Heap Unit) (id : Nat) (key : Key) : Option Objects.Value := do
  let (.normal v,_) ← Objects.get (fun _ _ _ u => (.typeError,u)) h id key (.object id) 1 | none
  return v

def select (form : Form) (ps : List Param) : Option Objects.Value := do
  let h := shape form ps
  match form.place with
  | .objectMethod _ => access h 1 methodKey
  | .classMethod _ true => access h 2 methodKey
  | .classMethod _ false =>
    let .object id ← access h 2 prototypeKey | none
    access h id methodKey
  | _ => return .object 4

def length (form : Form) (ps : List Param) : Option Async.Value := do
  let .object id ← select form ps | none
  let .primitive v ← access (shape form ps) id lengthKey | none
  return .scalar v

theorem selected (f : Form) (ps : List Param) : select f ps = some (.object 4) := by
  rcases f with ⟨g,(_|_|_|_|⟨_,(_|_)⟩)⟩ <;> rfl

theorem read_length (f : Form) (ps : List Param) : length f ps = some (number (arity ps)) := by
  rcases f with ⟨g,(_|_|_|_|⟨_,(_|_)⟩)⟩ <;> rfl

theorem all_plain (ps : List Param) (required : ∀ p ∈ ps, p.init = none) :
    arity ps = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have h := required p (List.Mem.head _)
    rcases p with ⟨name,init⟩
    dsimp only at h
    cases h
    exact congrArg Nat.succ (ih (fun p hp => required p (List.Mem.tail _ hp)))

theorem length_before_default (f : Form) (first : List Param)
    (x : String) (d : Default) (rest : List Param)
    (required : ∀ p ∈ first, p.init = none) :
    length f (first ++ ⟨x,some d⟩::rest) = some (number first.length) := by
  rw [read_length,arity_default _ _ _ _ required]

end JsProof.Test262.AsyncParams
