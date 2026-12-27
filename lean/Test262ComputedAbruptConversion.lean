import Test262ComputedAbruptHeap

/-!
Conversion of computed names through GetMethod, ToPrimitive with hint
string, and OrdinaryToPrimitive. The projection ends at the first primitive
result or thrown completion. Its caller accepts only thrown completions.
Unsupported execution, including a dangling heap address, returns none.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.KeyAbrupt
open Values Objects

inductive Fault where
  | unbound (name : String)
  | typeError
  | thrown (value : JSVal)
  deriving Repr, DecidableEq

inductive Event where
  | resolve (name : String)
  | read (receiver : ObjectId) (key : Method)
  | invoke (callee receiver : JSVal) (args : List JSVal)
  deriving Repr, DecidableEq

structure Evaluation where
  result : Except Fault JSVal
  store : Store
  events : List Event := []

def Evaluation.record (e : Evaluation) (earlier : List Event) : Evaluation :=
  {e with events := earlier ++ e.events}

def Evaluation.continue (e : Evaluation) (k : JSVal → Store → Option Evaluation) :
    Option Evaluation := do
  match e.result with
  | .error _ => some e
  | .ok v =>
    let next ← k v e.store
    return next.record e.events

theorem Evaluation.short {e : Evaluation} {f : Fault} (halt : e.result = .error f)
    (k : JSVal → Store → Option Evaluation) : e.continue k = some e := by
  rw [Evaluation.continue,halt]

def returning (h : Store) (v : JSVal) : Evaluation := ⟨.ok v,h,[]⟩
def typeError (h : Store) : Evaluation := ⟨.error .typeError,h,[]⟩

def raise (h : Store) : Option Evaluation :=
  match throwHarness h [] with
  | (.throwValue v,after) => some ⟨.error (.thrown v),after,[]⟩
  | _ => none

def body (b : Callable) (receiver : JSVal) (h : Store) : Option Evaluation :=
  match b with
  | .builtinToString =>
    -- No @@toStringTag, proxy, callable receiver or exotic receiver.
    some (returning h (.primitive (.text ((bytes "[object Object]").map Char.toNat))))
  | .builtinValueOf => some (returning h receiver)
  | .closure .raising => raise h
  | .closure (.returningNumber n) => some (returning h (number n))
  | .closure .returningObject =>
    let (id,after) := h.allocate plain
    some (returning after (.object id))

def call (s : Scope) (h : Store) (callee receiver : JSVal) (args : List JSVal) :
    Option Evaluation := do
  let some b := s.callable callee | return typeError h
  let out ← body b receiver h
  return out.record [.invoke callee receiver args]

def ordinary (s : Scope) (id : ObjectId) : List Method → Store → Option Evaluation
  | [],h => some (typeError h)
  | method::methods,h => do
    let f ← getMethodValue h id method
    let result ← if (s.callable f).isSome then do
      let applied ← call s h f (.object id) []
      applied.continue fun value after =>
        match value with
        | .object _ => ordinary s id methods after
        | _ => some (returning after value)
    else ordinary s id methods h
    return result.record [.read id method]

def stringHint : JSVal := .primitive (.text ((bytes "string").map Char.toNat))

def exoticResult (value : JSVal) (h : Store) : Option Evaluation :=
  match value with
  | .object _ => some (typeError h)
  | _ => some (returning h value)

def convertObject (s : Scope) (h : Store) (id : ObjectId) : Option Evaluation := do
  let f ← getMethodValue h id .exotic
  let out ← match f with
    | .primitive .undef | .primitive .null => ordinary s id [.toString,.valueOf] h
    | _ => do
      let applied ← call s h f (.object id) [stringHint]
      applied.continue exoticResult
  return out.record [.read id .exotic]

def toPrimitive (s : Scope) (v : JSVal) (h : Store) : Option Evaluation :=
  match v with
  | .object id =>
    -- Function objects as computed names require source-text conversion.
    if (s.callable v).isSome then none else convertObject s h id
  | _ => some (returning h v)

def resolve (s : Scope) (h : Store) (t : Term) : Option Evaluation := do
  guard (lowerName t.name)
  let value := lookup t.name s.global.toList
  match value with
  | none => return ⟨.error (.unbound t.name),h,[.resolve t.name]⟩
  | some v =>
    let out ← if t.call then call s h v .undef [] else some (returning h v)
    return out.record [.resolve t.name]

def computed (s : Scope) (h : Store) (t : Term) : Option Evaluation := do
  let first ← resolve s h t
  first.continue (toPrimitive s)

theorem resolve_first {s h t e f}
    (first : resolve s h t = some e) (abrupt : e.result = .error f) :
    computed s h t = some e := by
  rw [computed,first]
  exact e.short abrupt _

theorem unbound {s : Scope} {t : Term} (h : Store)
    (fresh : lowerName t.name = true) (absent : lookup t.name s.global.toList = none) :
    computed s h t =
      some ⟨.error (.unbound t.name),h,[.resolve t.name]⟩ := by
  refine resolve_first (f := .unbound t.name) ?_ rfl
  rw [resolve,fresh,absent]
  rfl
end JsProof.Test262.Classes.KeyAbrupt
