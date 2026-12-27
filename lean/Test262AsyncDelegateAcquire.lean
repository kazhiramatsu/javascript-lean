import Test262AsyncDelegateObject

/-!
GetIterator first reads @@asyncIterator. Only an absent or nullish
method permits the synchronous fallback. A successfully acquired next
method receives one explicit undefined on the first yield* request.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncDelegate

def missing : Reply → Bool
  | .normal (.primitive .undef) | .normal (.primitive .null) => true
  | _ => false

def callReply (q : Setup) (receiver : Nat) (args : List Objects.Value)
    (h : Store) : Reply → Reply × Store
  | .normal v => applyValue q h receiver args v
  | e => (e,h)

def takeNext (q : Setup) (h : Store) : Option (Reply × Store) := do
  let (method,t) ← read q h .next
  return callReply q 1 [.undef] t method

def iteratorResult (q : Setup) (isAsync : Bool) (h : Store) : Reply → Option (Reply × Store)
  | .normal (.object 1) => if isAsync then takeNext q h else none
  | .normal (.object _) => none
  | .normal _ => some (.typeError,h)
  | e => some (e,h)

def fromMethod (q : Setup) (isAsync : Bool) (h : Store) (method : Reply) :
    Option (Reply × Store) :=
  let (iter,t) := callReply q 0 [] h method
  iteratorResult q isAsync t iter

def fallback (q : Setup) (h : Store) : Option (Reply × Store) := do
  let (sync,t) ← read q h .synchronous
  fromMethod q false t sync

def acquire (q : Setup) (h : Store) : Option (Reply × Store) := do
  let (method,t) ← read q h .asynchronous
  if missing method then fallback q t else fromMethod q true t method

variable {q : Setup} {h t : Store} {r : Reply}

theorem uses_sync (readAsync : read q h .asynchronous = some (r,t))
    (absent : missing r = true) : acquire q h = fallback q t := by
  rw [acquire,readAsync]
  change (if missing r then fallback q t else fromMethod q true t r) = _
  rw [absent]
  rfl

theorem uses_async (readAsync : read q h .asynchronous = some (r,t))
    (present : missing r = false) : acquire q h = fromMethod q true t r := by
  rw [acquire,readAsync]
  change (if missing r then fallback q t else fromMethod q true t r) = _
  rw [present]
  rfl

theorem acquisition_throws {e : Objects.Value}
    (fail : read q h .asynchronous = some (.throwValue e,t)) :
    acquire q h = some (.throwValue e,t) := by
  rw [uses_async fail rfl]
  rfl

theorem acquisition_type {a : Atom}
    (readAsync : read q h .asynchronous = some (.normal (a.literal .asynchronous),t))
    (present : missing (.normal (a.literal .asynchronous)) = false) :
    acquire q h = some (.typeError,t) := by
  rw [uses_async readAsync present,fromMethod,callReply,non_callable]
  rfl

theorem next_lookup_throws {e : Objects.Value}
    (fail : read q h .next = some (.throwValue e,t)) :
    takeNext q h = some (.throwValue e,t) := by
  rw [takeNext,fail]
  rfl

theorem first_argument {body : Body}
    (method : q.member .next = .method body)
    (hit : read q h .next = some (.normal (.object Site.next.fn),t)) :
    takeNext q h = some (invoke .next (note t (.call .next (.object 1) [.undef])) body) := by
  rw [takeNext,hit]
  change some (applyValue q t 1 [.undef] (.object Site.next.fn)) = _
  rw [method_body method]

theorem next_not_callable {a : Atom}
    (hit : read q h .next = some (.normal (a.literal .next),t)) :
    takeNext q h = some (.typeError,t) := by
  rw [takeNext,hit]
  change some (applyValue q t 1 [.undef] (a.literal .next)) = _
  rw [non_callable]

end JsProof.Test262.AsyncDelegate
