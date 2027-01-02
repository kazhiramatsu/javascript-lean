import JModelResourceCall

/-!
Discarding an unsuccessful call blocks an assertion. Looking up the
prototype of the promise instead uses the heap returned by disposal.
Read-only checks preserve the incoming heap, including fresh symbols.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.Disposable
open Objects Test262 Test262.ResourceStack
open GeneratorMeta (V key flag)
open Flow (Runs)
open Flow.Linear (Code machine effect fetch require require_eq sequence lookup action)
variable {k : Family} {m t u : Machine} {i : ObjectId} {x : String} {op : Method}

def valueOf (k : Family) (x : String) (op : Method) : Code Machine V :=
  (invoke k x op).bind fun
    | .ok v => .done v
    | .error _ => .blocked "expected a successful method call"

theorem valueOf_eq (k : Family) (x : String) (op : Method) (s : Machine) :
    effect (valueOf k x op) s = success k s x op := by
  rw [valueOf,sequence,invoke_eq]
  apply continueAt
  rintro ⟨_ | _,_⟩ <;> rfl

def expression (k : Family) : ResourceStack.Expr → Code Machine V
  | .arg a => operand k a
  | .invoke x op => valueOf k x op
  | .field x => .read fun s =>
    fetch (ref k s x) fun i => fetch (load k s.heap i "disposed") .done
  | .extensible x => .read fun s =>
    require (load k s.heap 2 "Object" = some (.object 15)) <|
    require (load k s.heap 15 "isExtensible" = some (.object 16)) <|
    fetch (ref k s x) fun i => fetch (s.heap.node i) fun o => .done (flag o.extensible)
  | .promiseProto x => .read fun s =>
    require (load k s.heap 2 "Object" = some (.object 15)) <|
    require (load k s.heap 15 "getPrototypeOf" = some (.object 17)) <|
    (valueOf k x .dispose).bind fun
    | .object i => .read fun r =>
      fetch (r.heap.node i) fun o => fetch o.prototype fun j => .done (.object j)
    | _ => .blocked "expected a promise object"

def expectation (k : Family) : Expected → Code Machine V
  | .scalar a => scalarValue k a
  | .promiseProto => .read fun s =>
    require (load k s.heap 2 "Promise" = some (.object 18)) <|
    fetch (load k s.heap 18 "prototype") .done

theorem expression_eq (k : Family) (e : ResourceStack.Expr) (s : Machine) :
    effect (expression k e) s = evaluate k s e := by
  cases e with
  | arg a => exact operand_eq ..
  | invoke x op => exact valueOf_eq ..
  | field x =>
    rw [expression,effect,Flow.Linear.lookup]
    apply continueAt
    intro id
    rw [Flow.Linear.lookup]
    rfl
  | extensible x =>
    rw [expression,effect,require_eq]
    apply continueAt
    intro _
    rw [require_eq]
    apply continueAt
    intro _
    rw [Flow.Linear.lookup]
    apply continueAt
    intro i
    rw [Flow.Linear.lookup]
    rfl
  | promiseProto x =>
    rw [expression,effect,require_eq]
    apply continueAt
    intro _
    rw [require_eq]
    apply continueAt
    intro _
    rw [sequence,valueOf_eq]
    apply continueAt
    rintro ⟨v,t⟩
    cases v <;> try rfl
    dsimp only
    rw [effect,Flow.Linear.lookup]
    apply continueAt
    intro o
    rw [Flow.Linear.lookup]
    rfl

theorem expectation_eq (k : Family) (e : Expected) (s : Machine) :
    effect (expectation k e) s = expected k s e := by
  cases e with
  | scalar => exact scalarValue_eq ..
  | promiseProto =>
    rw [expectation,effect,require_eq]
    apply continueAt
    intro _
    rw [Flow.Linear.lookup]
    rfl

end JsProof.JSCert.Registered.Disposable
