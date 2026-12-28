import Test262ForwardFailureSyntax

/-! Ordinary RegExp literals have no internal [[Call]]. Their pattern
characters are unobserved here. Empty arrays and object literals are
fresh non-callable objects as well. Evaluation preserves left-to-right
allocation order. The only callable operand is a designated empty
function constructed in the child realm. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ForwardFailure
open DescriptorScripts (Store V normalObject)
open Objects.FunctionGate (Method usable)
open FunctionGate (active methodId proto compiled accessible)

def fresh (h : Store) (o : Objects.Object) : V × Store :=
  let (i,t) := h.allocate o
  (.object i,t)

def value (h : Store) : Argument → V × Store
  | .value v => FunctionGate.materialize h v
  | .array => fresh h (Objects.Arrays.build (some DescriptorScripts.root) 0 [])
  | .regexp _ => fresh h normalObject

def arguments (h : Store) : List Argument → List V × Store
  | [] => ([],h)
  | a :: rest =>
    let (v,s) := value h a
    let (vs,t) := arguments s rest
    (v::vs,t)

theorem regexp_noncallable {h : Store} {body v s}
    (heap : FunctionGate.initial.nodes.length ≤ h.nodes.length)
    (ok : value h (.regexp body) = (v,s)) : usable active s v = false := by
  cases ok
  exact FunctionGate.instance_not_callable heap h

def loaded (h : Store) (m : Method) :=
  accessible h proto m && accessible h (methodId m) .call

def invoke (h : Store) (route : Route) (vs : List V) : Bool :=
  match route,vs with
  | .native m,x :: args => loaded h m && FunctionGate.blocked h x args m
  | .savedApply,x :: args => loaded h .apply && FunctionGate.blocked h x args .apply
  | .remoteFunction m,args =>
    accessible h compiled m && FunctionGate.blocked h (.object compiled) args m
  | .reflected,[x,_,_] => !usable active h x
  | _,_ => false

def rejected (h : Store) (r : Request) : Option (Home × Store) := do
  let (vs,t) := arguments h r.inputs
  guard (invoke t r.path vs)
  return (r.path.home,t)

def Called (h : Store) (m : Method) (x : V) (args : List V) :=
  Objects.FunctionGate.stopIfIneligible active h (args.head?.getD .undef) args.tail x m =
    some (.typeError,h)

inductive Rejected (h : Store) : Route → List V → Prop where
  | native : loaded h m = true → Called h m x args → Rejected h (.native m) (x::args)
  | saved : loaded h .apply = true → Called h .apply x args → Rejected h .savedApply (x::args)
  | remote : accessible h compiled m = true → Called h m (.object compiled) args →
      Rejected h (.remoteFunction m) args
  | reflected : usable active h x = false → Rejected h .reflected [x,v,a]

theorem before_list {h : Store} {x : V} (no : usable active h x = false)
    (read : Objects.FunctionDispatch.ListFrom DescriptorScripts.State)
    (call : Objects.FunctionDispatch.Invoke DescriptorScripts.State) (v a : V) :
    Objects.FunctionDispatch.run active read call h v (.apply a) x = some (.typeError,h) := by
  apply Objects.FunctionDispatch.noncallable
  rintro i rfl
  exact no

theorem caused {h route vs} (ok : invoke h route vs = true) : Rejected h route vs := by
  cases route with
  | native m =>
    cases vs with
    | nil => cases ok
    | cons x args =>
      obtain ⟨ready,failed⟩ := Bool.and_eq_true_iff.mp ok
      exact .native ready (FunctionGate.fails failed)
  | savedApply =>
    cases vs with
    | nil => cases ok
    | cons x args =>
      obtain ⟨ready,failed⟩ := Bool.and_eq_true_iff.mp ok
      exact .saved ready (FunctionGate.fails failed)
  | remoteFunction =>
    obtain ⟨ready,failed⟩ := Bool.and_eq_true_iff.mp ok
    exact .remote ready (FunctionGate.fails failed)
  | reflected =>
    cases vs with
    | nil => cases ok
    | cons x rest =>
      cases rest with
      | nil => cases ok
      | cons v more =>
        cases more with
        | nil => cases ok
        | cons a tail =>
          cases tail with
          | cons => cases ok
          | nil =>
            rw [invoke,Bool.not_eq_true'] at ok
            exact .reflected ok

theorem from_method {h r realm t} (ok : rejected h r = some (realm,t)) :
    realm = r.path.home ∧ ∃ vs, arguments h r.inputs = (vs,t) ∧ Rejected t r.path vs := by
  unfold rejected at ok
  cases step : arguments h r.inputs with
  | mk vs s =>
    rw [step] at ok
    obtain ⟨bad,eq⟩ := DescriptorScripts.guard_then.mp ok
    cases eq
    exact ⟨rfl,vs,rfl,caused bad⟩

end JsProof.Test262.ForwardFailure
