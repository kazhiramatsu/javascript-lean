import Test262FunctionNewRealm
import Test262AsyncActivationFrame
import ObjectGlobalFunction
import ObjectReflectConstruct
import Test262TemplateValuesObject

/-!
An active ECMAScript function environment carries its own [[NewTarget]], independently of the this binding. The projected body assigns that value through the global var binding and falls through. Every successful construction checks allocation at the newTarget prototype before entering that body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallTarget
open JsProof.Objects
open GeneratorMeta (V key num unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken)
open FunctionNew (ordinary deny)
open TopLevel (varProperty)
open AsyncActivation (Receiver bindThis)
open FunctionDispatch (Request)

abbrev Store := Heap Unit
def slot := key "newTarget"
def global := 4
def null := Objects.Value.primitive .null

structure Frame where
  callee : ObjectId
  receiver : Option V
  args : List V
  newTarget : Option ObjectId

def Frame.value (e : Frame) : V :=
  match e.newTarget with
  | none => .undef
  | some i => .object i

/-- Lexical environments (including arrow environments) do not have
their own this binding. A constructor can expose new.target even before
its derived this binding has been initialized by super. -/
def getNewTarget : List (Option Frame) → Option V
  | [] => none
  | none::tail => getNewTarget tail
  | some e::_ => some e.value

def call (global : ObjectId) (strict : Bool) (f : ObjectId) (recv : Receiver) (args : List V) :
    Frame := ⟨f,some (bindThis global strict recv),args,none⟩

def enter (f n : ObjectId) (args : List V) (self : Option ObjectId) : Frame :=
  ⟨f,self.map Objects.Value.object,args,some n⟩

theorem called (global : ObjectId) (strict : Bool) (f : ObjectId)
    (recv : Receiver) (args : List V) (outer : List (Option Frame)) :
    let e := call global strict f recv args
    getNewTarget (some e::outer) = some .undef ∧
    e.receiver = some (bindThis global strict recv) := ⟨rfl,rfl⟩

theorem entered (f n : ObjectId) (args : List V) (self) (outer : List (Option Frame)) :
    getNewTarget (some (enter f n args self)::outer) = some (.object n) := rfl

theorem lexical (count : Nat) (e : Frame) (outer : List (Option Frame)) :
    getNewTarget (List.replicate count none ++ some e::outer) = some e.value := by
  induction count with
  | zero => rfl
  | succ i ih => rw [List.replicate_succ]; exact ih

theorem derived_this (f n this : ObjectId) (args : List V) :
    let before := enter f n args none
    let after := enter f n args (some this)
    before.receiver = none ∧ after.receiver = some (.object this) ∧
    before.value = .object n ∧ after.value = before.value := ⟨rfl,rfl,rfl,rfl⟩

def save (old : V) (e : Frame) (h : Store) : Option (Outcome Unit V) := do
  let v ← getNewTarget [some e]
  let t ← GlobalVar.write global h slot old v
  pure (.normal .undef,t)

def Recorded (strict : Bool) (old : V) (e : Frame) (h t : Store) :=
  getNewTarget [some e] = some e.value ∧
  GlobalVar.Assigned global deny strict h slot old e.value t ∧
  Get deny t global slot (.object global) 1 (.normal e.value,t)

theorem recorded (strict : Bool) {e : Frame} {h t : Store}
    (ok : save old e h = some (.normal .undef,t)) : Recorded strict old e h t := by
  obtain ⟨v,got,ok⟩ := unpack ok
  cases got
  obtain ⟨u,wrote,ok⟩ := unpack ok
  cases ok
  have w := GlobalVar.assigned deny wrote strict
  refine ⟨rfl,w,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,read⟩ := w
  exact read

def body (f n : ObjectId) (args : List V) (old : V) : FunctionNew.Base.Body Unit :=
  fun self h => save old (enter f n args (some self)) h

def New (strict : Bool) (f n : ObjectId) (args : List V) (old : V) (h : Store)
    (self : ObjectId) (t : Store) :=
  FunctionNew.Base.Constructed deny (body f n args old) 0 n h.nodes.length h
    (.normal (.object self),t) ∧
  ∃ proto intermediate ready,
    Get deny h n (key "prototype") (.object n) h.nodes.length (.normal proto,intermediate) ∧
    intermediate.allocate (FunctionNew.Base.fresh 0 proto) = (self,ready) ∧
    intermediate.node self = none ∧
    ready.node self = some (FunctionNew.Base.fresh 0 proto) ∧
    Recorded strict old (enter f n args (some self)) ready t

theorem constructed (strict : Bool) {f n : ObjectId} {args : List V} {old proto : V}
    {h intermediate ready t : Store} {self : ObjectId}
    (read : Get deny h n (key "prototype") (.object n) h.nodes.length (.normal proto,intermediate))
    (alloc : intermediate.allocate (FunctionNew.Base.fresh 0 proto) = (self,ready))
    (ran : body f n args old self ready = some (.normal .undef,t)) :
    New strict f n args old h self t := by
  obtain ⟨absent,node,_⟩ := FunctionNew.Base.entered_at alloc
  exact ⟨FunctionNew.Base.returned_primitive read alloc ran,proto,intermediate,ready,
    read,alloc,absent,node,recorded strict ran⟩

end JsProof.Test262.CallTarget
