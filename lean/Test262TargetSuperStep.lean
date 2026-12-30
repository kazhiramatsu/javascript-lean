import Test262CallTarget
import SuperCall
import ObjectSuperReference

/-!
An explicit derived this slot is separate from the heap. Constructor lookup and argument evaluation precede construction. Even on duplicate binding, heap effects survive with the earlier receiver. Outside marks unsupported model inputs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TargetSuper
open JsProof.Objects
open GeneratorMeta (V key num unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken)
open FunctionNew (ordinary deny)
open TopLevel (varProperty)
open AsyncActivation (Receiver bindThis)
open FunctionDispatch (Request)
open CallTarget (slot global read save call null initial Store enter)

inductive Why where
  | invalid | uninitialized | duplicate | outside
  deriving Repr, DecidableEq

structure State where
  heap : Store
  bound : Option ObjectId := none

abbrev Reply := SuperCall.Reply State Why
abbrev Build := Store → ObjectId → List V → ObjectId → Option (ObjectId × Store)
abbrev Evaluate := State → Reply (List V)

def value (s : State) : Reply ObjectId :=
  match s.bound with
  | none => (.error .uninitialized,s)
  | some i => (.ok i,s)

def parent (fn : ObjectId) (s : State) : Reply ObjectId :=
  match s.heap.node fn with
  | some {prototype := some p,..} => (.ok p,s)
  | _ => (.error .outside,s)

def invoke (build : Build) (s : State) (fn : ObjectId) (xs : List V) (n : ObjectId) :
    Reply ObjectId :=
  match build s.heap fn xs n with
  | none => (.error .outside,s)
  | some (i,t) => (.ok i,{s with heap := t})

def bind (s : State) (v : ObjectId) : Reply Unit :=
  if s.bound.isSome then (.error .duplicate,s) else (.ok (),{s with bound := some v})

def args (xs : List V) : Evaluate := fun s => (.ok xs,s)

def ops (fn expected : ObjectId) (arguments : Evaluate) (build : Build) :
    SuperCall.Ops State Why ObjectId (List V) ObjectId where
  lookup := parent fn
  arguments := arguments
  constructor i := decide (i = expected)
  typeError := .invalid
  construct := invoke build
  bindThis := bind
  elements s _ := (.ok (),s)

def Ran (fn p : ObjectId) (arguments : Evaluate) (build : Build) (n : ObjectId)
    (s : State) (out : SuperCall.Receipt State Why ObjectId) :=
  SuperCall.Evaluates (ops fn p arguments build) n s out

theorem super_enter {s t fn p arguments build n xs self next}
    (look : parent fn s = (.ok p,s)) (evaluated : arguments s = (.ok xs,t))
    (ready : t.bound = none) (built : build t.heap p xs n = some (self,next)) :
    Ran fn p arguments build n s (.normal self,⟨next,some self⟩) := by
  have invokeOk : invoke build t p xs n = (.ok self,⟨next,none⟩) := by
    unfold invoke
    rw [built]
    cases t
    cases ready
    rfl
  exact .normal look evaluated (decide_eq_true rfl) invokeOk rfl rfl

theorem super_again {s t fn p arguments build n xs self next old}
    (look : parent fn s = (.ok p,s)) (evaluated : arguments s = (.ok xs,t))
    (ready : t.bound = some old) (built : build t.heap p xs n = some (self,next)) :
    Ran fn p arguments build n s (.stopped .bindThis .duplicate,⟨next,some old⟩) := by
  have invokeOk : invoke build t p xs n = (.ok self,⟨next,some old⟩) := by
    unfold invoke
    rw [built]
    cases t
    cases ready
    rfl
  exact .binding look evaluated (decide_eq_true rfl) invokeOk rfl

theorem forward {fn p arguments build n s self t}
    (done : Ran fn p arguments build n s (.normal self,t)) :
    ∃ xs u, parent fn s = (.ok p,s) ∧ arguments s = (.ok xs,u) ∧ u.bound = none ∧
      build u.heap p xs n = some (self,t.heap) ∧ t.bound = some self := by
  cases done with
  | normal look evaluated gate called bound fields =>
    dsimp only [ops] at look evaluated gate called bound fields
    cases of_decide_eq_true gate
    cases fields
    have located := look
    unfold parent at look
    split at look <;> cases look
    unfold invoke at called
    split at called <;> cases called
    unfold bind at bound
    split at bound
    · cases bound
    · rename_i absent
      cases bound
      refine ⟨_,_,located,evaluated,?_,?_,rfl⟩
      · exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp (Bool.eq_false_iff.mpr absent))
      · assumption

end JsProof.Test262.TargetSuper
