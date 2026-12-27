import Test262PromiseLiftPerform

/-!
Only a callable onFinally creates the two fresh non-constructible wrappers. Invoke reads then on a boxed primitive if necessary and calls the function on the original receiver. A non-callable value throws TypeError before a call can be logged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseLift
open Objects (ObjectId)

def isObject : Val → Bool
  | .object _ => true
  | _ => false

def callable : Val → Bool
  | .object id => constructor id || id == builtin || id == thenFinally || id == catchFinally ||
      id == watch || id == thrower || id == voidHook || id == getter || id == poison || id == executor
  | _ => false

def first : List Val → Val
  | x :: _ => x
  | _ => undef

def second : List Val → Val
  | _ :: x :: _ => x
  | _ => undef

def wrapper (reject : Bool) := Objects.Value.object (if reject then catchFinally else thenFinally)

def arguments (v : Val) : Val × Val :=
  if callable v then (wrapper false,wrapper true) else (v,v)

def functionOf (id : ObjectId) : Option AsyncPromiseFinally.Generated :=
  if id == thenFinally then some (.thenFinally false)
  else if id == catchFinally then some (.thenFinally true)
  else none

theorem generated (b : Bool) :
    let id := if b then catchFinally else thenFinally
    let fn := AsyncPromiseFinally.Generated.thenFinally b
    functionOf id = some fn ∧ fn.name = [] ∧ fn.arity = 1 ∧
    AsyncPromiseFinally.helper fn = false ∧
    AsyncPromiseFinally.construct (.generated fn) (.generated fn) = .typeError := by
  intro id fn
  refine ⟨?_,rfl,rfl,AsyncPromiseFinally.cannot_construct _⟩
  cases b <;> rfl

theorem routed (v : Val) (f : callable v = true) :
    arguments v = (wrapper false,wrapper true) ∧
    AsyncPromiseFinally.Route.cleanup.arguments =
      [.generated (.thenFinally false),.generated (.thenFinally true)] := by
  rw [arguments,f]
  exact ⟨rfl,rfl⟩

theorem noncallable (v : Val) (f : callable v = false) : arguments v = (v,v) := by
  rw [arguments,f]
  rfl

def dispatch (base : Target) (a b fn : Val) (h : Heap) : Option End :=
  if callable fn then
    match fn with
    | .object id =>
      let t := log h (.invoke id base.value [a,b])
      if id == watch then some (.normal (.object payload),t)
      else if id == voidHook then some (.normal undef,t)
      else if id == thrower then some (.throwValue (.object errorId),t)
      else if id == builtin then perform base a b t
      else none
    | _ => none
  else some (.typeError,h)

def invoke (h : Heap) (base : Target) (a b : Val) : Option End :=
  match base.value with
  | .primitive .null | .primitive .undef => some (.typeError,h)
  | _ => resume (read h base.location thenKey base.value) (dispatch base a b)

theorem dispatch_denied (base : Target) (a b fn : Val) (h : Heap)
    (no : callable fn = false) : dispatch base a b fn h = some (.typeError,h) := by
  unfold dispatch
  rw [no]
  rfl

theorem capture (base : Target) (a b : Val) (h : Heap) :
    dispatch base a b (.object watch) h =
      some (.normal (.object payload),log h (.invoke watch base.value [a,b])) := rfl

theorem throw_call (base : Target) (a b : Val) (h : Heap) :
    dispatch base a b (.object thrower) h =
      some (.throwValue (.object errorId),log h (.invoke thrower base.value [a,b])) := rfl

theorem invoke_object {base : Target} (h : Heap) (a b : Val) {id : ObjectId}
    (obj : base.value = .object id) :
    invoke h base a b = resume (read h base.location thenKey (.object id)) (dispatch base a b) := by
  unfold invoke
  rw [obj]

theorem access_throw {base : Target} {h k : Heap} {e a b : Val} {id : ObjectId}
    (obj : base.value = .object id)
    (failure : read h base.location thenKey base.value = some (.throwValue e,k)) :
    invoke h base a b = some (.throwValue e,k) := by
  rw [obj] at failure
  rw [invoke_object h a b obj,failure]
  rfl

end JsProof.Test262.PromiseLift
