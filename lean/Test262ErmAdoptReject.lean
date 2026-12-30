import Test262ErmAdoptRef

/-!
Resolve receiver and arguments before the built-in check, keeping the post-argument heap on rejection. An uncalled closure is projected to a fresh callable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmAdopt
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family load gate Reads load_iff)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame Env resolve hooks)
open ErmOrder (Method)
open ErmLocal (runLocal local_trace stack useName)

open ErmSync (log compare)

open ResourceEffect (Op ValueExpr)

inductive Reason where
  | type | closed
  deriving DecidableEq

def Reason.tag : Reason → String
  | .type => "TypeError"
  | .closed => "ReferenceError"

def Reason.ctor : Reason → Nat
  | .type => 20
  | .closed => 21

def Reason.ex : Reason → Resources.Failure
  | .type => .typeError
  | .closed => .referenceError

structure Attempt where
  reason : Reason
  method : String
  args : List ValueExpr

def Attempt.commands (a : Attempt) : List ResourceEffect.Op :=
  if a.reason = .closed then [stack .sync,.close "stack" false] else [stack .sync]

def Reason.slot : Reason → Resources.Phase
  | .closed => .disposed
  | .type => .pending []

def reject (a : Attempt) (h : World) : Option World := do
  guard (load .sync h 2 a.reason.tag = some (.object a.reason.ctor))
  let f ← runLocal .sync ["stack"] a.commands h
  let i ← resolve f "stack" a.method
  let (r,t) ← ResourceEffect.arguments f a.method a.args
  guard (t.heap.extra.stacks i = some (.sync,a.reason.slot))
  let (.error (.builtin e),u) ← Resources.register (hooks t.env) .sync (.object i) r t.heap | none
  guard (e = a.reason.ex)
  pure u

def Denied (a : Attempt) (h t : World) : Prop :=
  Reads .sync h 2 a.reason.tag (.object a.reason.ctor) ∧
    ∃ g f i r u, ErmLocal.frame .sync ["stack"] h = some g ∧
      ResourceEffect.Trace a.commands g f ∧ resolve f "stack" a.method = some i ∧
      ResourceEffect.arguments f a.method a.args = some (r,u) ∧
      u.heap.extra.stacks i = some (.sync,a.reason.slot) ∧
      Resources.register (hooks u.env) .sync (.object i) r u.heap =
        some (.error (.builtin a.reason.ex),t)

theorem denied {a h t} (ok : reject a h = some t) : Denied a h t := by
  obtain ⟨_,ctor,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨f,ops,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨i,read,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨r,u⟩,args,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,slot,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨v,q⟩,failure,last⟩ := Assign.bind_some_iff.mp rest
  cases v <;> try cases last; done
  rename_i e
  cases e <;> try cases last; done
  obtain ⟨_,err,tail⟩ := Assign.bind_some_iff.mp last
  cases tail
  rw [gate.mp err] at failure
  obtain ⟨g,frame,trace⟩ := local_trace ops
  exact ⟨load_iff.mp (gate.mp ctor),g,f,i,r,u,frame,trace,read,args,gate.mp slot,failure⟩

/-- A closed stack fails even for a callable argument. No callback
    side effect is consulted and the argument heap survives. -/
theorem closed_no_call {h : World} {i} (stop : h.extra.stacks i = some (.sync,.disposed))
    (env : Env) (r : Resources.Request) :
    Resources.register (hooks env) .sync (.object i) r h =
      some (.error (.builtin .referenceError),h) :=
  Resources.denied (Resources.closed stop).2.1 _ _

def invalid (method : String) (args : List Nat) : Attempt :=
  ⟨.type,method,args.map (fun n => .literal (num n))⟩

def late (n : Nat) : Attempt := ⟨.closed,"defer",[.closure ⟨false,.result (num n)⟩]⟩

end JsProof.Test262.ErmAdopt
