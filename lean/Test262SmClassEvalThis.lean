import Test262SmClassEvalRead

/-!
The derived constructor owns a single mutable this binding. Allocate the base result before attempting to bind, even on a repeated call. The typeof operation evaluates this and propagates the early error.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassEval
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready next)
open TryCatch (World)
open Classes.Derived (State Env install intrinsic functionPrototype objectPrototype)


open Classes.Derived (readThis superCall runBase bindReceiver)
open EvalResult (Completion)

structure Activation where
  frame : State
  errors : World

abbrev ResultOf := EvalResult.Completion × Activation

def emptyBase : Classes.Derived.Parent := {name:=none}
def derived : Classes.Derived.Definition := ⟨"",true,some emptyBase,none,none⟩

def create (env : Env) (name : Option String) (errors : World) : Activation :=
  let (base,u) := install env none functionPrototype (some objectPrototype)
  let (child,v) := install u name base.ctor (some base.proto)
  ⟨({env:=v,parent:=some base,child}: State).note .enter,errors⟩

def rejectThis (s : Activation) : ResultOf :=
  (.thrown (.object s.errors.nodes.length),{s with errors:=next .reference s.errors})

def self (inspect : Bool) (s : Activation) : ResultOf :=
  let r := {s with frame:=s.frame.note .readThis}
  match s.frame.self with
  | none => rejectThis r
  | some i => (.normal (if inspect then str "object" else .object i),r)

theorem before {s : Activation} (uninitialized : s.frame.self = none) (inspect : Bool) :
    readThis s.frame = (.raised .readThis,s.frame.note .readThis) ∧
    self inspect s = rejectThis {s with frame:=s.frame.note .readThis} := by
  rw [readThis,uninitialized,self,uninitialized]
  exact ⟨rfl,rfl⟩

theorem after {s : Activation} {i} (ok : s.frame.self = some i) :
    readThis s.frame = (.normal,s.frame.note .readThis) ∧
    self false s = (.normal (.object i),{s with frame:=s.frame.note .readThis}) ∧
    self true s = (.normal (str "object"),{s with frame:=s.frame.note .readThis}) := by
  rw [readThis,ok,self,self,ok]
  exact ⟨rfl,rfl,rfl⟩

def instanceObj (s : Activation) : Object := {prototype:=some s.frame.child.proto}

def base (s : Activation) : Activation :=
  let invoked := s.frame.note .superCall
  {s with frame:=invoked.withHeap (invoked.env.h.allocate (instanceObj s)).2}

def bound (s : Activation) : Activation :=
  {base s with frame:={(base s).frame with self:=some s.frame.env.h.nodes.length}}

def bindNow (s : Activation) : ResultOf :=
  match s.frame.self with
  | none => (.normal (.object s.frame.env.h.nodes.length),bound s)
  | some _ => rejectThis (base s)

theorem constructed (s : Activation) :
    runBase emptyBase (s.frame.note .superCall) =
      some (s.frame.env.h.nodes.length,(base s).frame) ∧
    s.frame.env.h.node s.frame.env.h.nodes.length = none ∧
    (base s).frame.env.h.node s.frame.env.h.nodes.length = some (instanceObj s) ∧
    (base s).frame.self = s.frame.self :=
  ⟨rfl,s.frame.env.h.allocate_fresh (instanceObj s),s.frame.env.h.node_allocate (instanceObj s),rfl⟩

theorem initialize_once {s : Activation} (old : s.frame.self = none) :
    superCall derived s.frame = some (.normal,(bound s).frame) ∧
    (bound s).frame.self = some s.frame.env.h.nodes.length ∧
    bindNow s = (.normal (.object s.frame.env.h.nodes.length),bound s) := by
  refine ⟨?_,rfl,by rw [bindNow,old]⟩
  change bindReceiver none s.frame.env.h.nodes.length (base s).frame = _
  have unset : (base s).frame.self = none := old
  rw [bindReceiver,unset];rfl
  · intro k no;cases no

theorem initialize_twice {s : Activation} {id} (old : s.frame.self = some id) :
    superCall derived s.frame = some (.raised .repeated,(base s).frame) ∧
    (base s).frame.self = some id ∧ bindNow s = rejectThis (base s) :=
  ⟨Classes.Derived.super_after_base (parent:=emptyBase) rfl (constructed s).1 old,
    old,by rw [bindNow,old]⟩

def execute (l : Leaf) (s : Activation) : ResultOf :=
  match l with
  | .read => self false s
  | .typeofThis => self true s
  | .superCall => bindNow s
  | .superThenRead =>
    let (e,t) := bindNow s
    match e with
    | .normal _ => self false t
    | _ => (e,t)

theorem super_then_read {s : Activation} (ok : s.frame.self = none) :
    execute .superThenRead s = (.normal (.object s.frame.env.h.nodes.length),
      {bound s with frame:=(bound s).frame.note .readThis}) := by
  have h := initialize_once ok
  simp only [execute,h.2.2]
  exact (after h.2.1).2.1

theorem repeat_read {s : Activation} {i} (ok : s.frame.self = some i) :
    execute .superThenRead s = rejectThis (base s) := by
  rw [execute,(initialize_twice ok).2.2]
  rfl

theorem transfer (l : Leaf) (s : Activation) :
    EvalResult.transfer (execute l s).1 = (execute l s).1 := by
  cases e : s.frame.self with
  | none =>
    cases l with
    | read => rw [execute,(before e false).2];rfl
    | typeofThis => rw [execute,(before e true).2];rfl
    | superCall => rw [execute,(initialize_once e).2.2];rfl
    | superThenRead => rw [super_then_read e];rfl
  | some i =>
    cases l with
    | read => rw [execute,(after e).2.1];rfl
    | typeofThis => rw [execute,(after e).2.2];rfl
    | superCall => rw [execute,(initialize_twice e).2.2];rfl
    | superThenRead => rw [repeat_read e];rfl

end JsProof.Test262.SmClassEval
