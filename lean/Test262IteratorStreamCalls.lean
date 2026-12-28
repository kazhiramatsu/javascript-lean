import Test262IteratorStreamCallback

/-!
Prototype dispatch for shared generator and helper objects. The same
next and return methods serve direct requests, early close, eager
consumers, and nested helper requests. The actual receiver selects
the suspended generator.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorStream
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method Binding staticRead hidden iterProto)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration.Helper (Request)
open IteratorTrace (Cell Memory Response data save stuck root arrayProto helperProto)
open Iteration (Record)

open IteratorTrace (nextFn returnFn valuesFn dispatch dispatch_iff)

def callable (env : Env) (_ : Memory) (fn : ObjectId) : Bool :=
  (env.callbacks.lookup fn).isSome ||
    [nextFn,returnFn,valuesFn,identityFn,advanceFn,closeFn,arrayNext].contains fn

def hooks (env : Env) (op : Calls Cell) : Hooks Cell := ⟨op,callable env⟩

def completed (h : Memory) : Option Response → Response
  | none => stuck h
  | some out => out

theorem complete_ok {h opt} (valid : (data (completed h opt).2).invalid = false) :
    opt = some (completed h opt) := by
  cases opt with
  | some => rfl
  | none => cases valid

def method (env : Env) (op : Calls Cell) (fn i : ObjectId) (h : Memory) : Response :=
  if fn = identityFn then (.normal (.object i),h)
  else if fn = advanceFn then resume h i false .next
  else if fn = closeFn then resume h i false .leave
  else if fn = arrayNext then resume h i true .next
  else if fn = valuesFn then completed h (arrayValues h i)
  else if fn = nextFn then completed h (dispatch (hooks env op) h i .next)
  else if fn = returnFn then completed h (dispatch (hooks env op) h i .leave)
  else stuck h

def forward (env : Env) (op : Calls Cell) (fn : ObjectId) (self : V)
    (args : List V) (h : Memory) : Response :=
  match self,args with
  | .object i,[] => method env op fn i h
  | .primitive .undef,_ =>
    match env.callbacks.lookup fn with
    | none => stuck h
    | some f => completed h (invokeCallback h env.strict f args)
  | _,_ => stuck h

def calls (env : Env) : Nat → Calls Cell
  | 0 => fun _ _ _ h => stuck h
  | n+1 => forward env (calls env n)

def call (env : Env) := calls env 10

def ops (env : Env) : Hooks Cell := hooks env (call env)

theorem identity (env : Env) (h i) :
    call env identityFn (.object i) [] h = (.normal (.object i),h) := rfl

theorem next_generator (env : Env) (n : Nat) (h i) :
    calls env (n+1) advanceFn (.object i) [] h = resume h i false .next := rfl

theorem close_generator (env : Env) (n : Nat) (h i) :
    calls env (n+1) closeFn (.object i) [] h = resume h i false .leave := rfl

theorem helper {env : Env} {h i n} (q : Request)
    (valid : (data (calls env (n+1)
      (if q = .next then nextFn else returnFn) (.object i) [] h).2).invalid = false) :
    IteratorTrace.Dispatched (hooks env (calls env n)) h i q
      (calls env (n+1) (if q = .next then nextFn else returnFn) (.object i) [] h) := by
  let inner := dispatch (hooks env (calls env n)) h i q
  have eq : calls env (n+1) (if q = .next then nextFn else returnFn) (.object i) [] h =
      completed h inner := by cases q <;> rfl
  rw [eq] at valid ⊢
  exact dispatch_iff.mp (complete_ok valid)

theorem callback_run {env : Env} {h fn f args n}
    (found : env.callbacks.lookup fn = some f)
    (valid : (data (calls env (n+1) fn .undef args h).2).invalid = false) :
    invokeCallback h env.strict f args = some (calls env (n+1) fn .undef args h) := by
  have eq : calls env (n+1) fn .undef args h = completed h (invokeCallback h env.strict f args) := by
    change forward env (calls env n) fn .undef args h = _
    unfold forward
    rw [found]
    cases args <;> rfl
  rw [eq] at valid ⊢
  exact complete_ok valid

def context (env : Env) : Iteration.Guard.Context Cell :=
  ⟨ops env,Symbols.Constant.toPrimitive.id,fun _ => none,fun h => (.undef,(stuck h).2)⟩

def applyMethod (env : Env) (i : ObjectId) : Response → Response
  | (.normal (.object fn),h) =>
    if callable env h fn then call env fn (.object i) [] h else (.typeError,h)
  | (.typeError,h) => (.typeError,h)
  | (.throwValue e,h) => (.throwValue e,h)
  | (.normal _,h) => (.typeError,h)

def access (env : Env) (h : Memory) (i : ObjectId) (k : Key) : Option Response := do
  let read ← get (call env) h i k (.object i) h.nodes.length
  return applyMethod env i read

theorem access_iff {env h i k out} :
    access env h i k = some out ↔
    ∃ read, Get (call env) h i k (.object i) h.nodes.length read ∧
      out = applyMethod env i read := by
  constructor
  · intro ok
    obtain ⟨read,hit,eq⟩ := unpack ok
    cases eq
    exact ⟨read,get_iff.mpr hit,rfl⟩
  · rintro ⟨_,hit,rfl⟩
    exact repack (get_iff.mp hit) rfl
end JsProof.Test262.IteratorStream
