import FlowDefineClass

/-!
An explicit super call reads the active constructor's prototype before
evaluating arguments. A second call can execute the parent and only then
fail to initialize the same this binding twice.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Heritage

def construct (m : Module) (nt : Nat) (args : List Val) : Option Nat → Action Val
  | none => Act.stop .typeError
  | some base =>
    Act.bind (Construction.checked m base nt) fun path => Construction.build m path args

def bindReceiver (id loc : Nat) : Val → Action Val
  | .object target => .read fun s =>
    match Module.entryAt s.heap.extra.cells loc with
    | none => .blocked "dangling this binding"
    | some (some _) => Act.stop .referenceError
    | some none =>
      .write {s with heap := Env.replaceCell s.heap loc (.object target)}
        (initFields id target false)
  | _ => .blocked "non-object construction result"

structure Active where
  id : Nat
  target : Nat
  location : Nat
  parent : Option Nat

def active (s : World) : Option Active := do
  let ⟨_,.direct (.object i),false⟩ ← Env.find "super()" s.frames | none
  let ⟨_,.direct (.object nt),false⟩ ← Env.find "new.target" s.frames | none
  let loc ← Env.thisSlot s.frames
  let fn ← s.heap.node i
  return ⟨i,nt,loc,fn.prototype⟩

def callSuper (m : Module) (args : Action (List Val)) : Action Val :=
  .read fun s =>
    match active s with
    | none => .blocked "missing super constructor"
    | some a =>
      Act.bind args fun vs =>
      Act.bind (construct m a.target vs a.parent) (bindReceiver a.id a.location)

/-- The implicit constructor forwards the actual list without a spread
or an array iterator. It has no body that could read a this binding. -/
def forward (m : Module) (id nt : Nat) (args : List Val) : Action Val :=
  .read fun s =>
    match s.heap.node id with
    | none => .blocked "missing derived constructor"
    | some fn =>
      Act.bind (construct m nt args fn.prototype) fun
        | .object target => initFields id target false
        | _ => .blocked "non-object construction result"

def finishDerived : Val → Action Val
  | .object target => Act.pure (.object target)
  | .primitive .undef => Act.thisValue
  | _ => Act.stop .typeError

end JsProof.Flow.Heritage
