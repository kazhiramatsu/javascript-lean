import ObjectResourceUse

/-! Registration methods. The open check precedes validation and
GetMethod. Evaluating an argument is the responsibility of the caller.
The post-lookup stack must still be pending. Moving or disposing it
inside a getter needs identity for the detached List and is left open. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Resources

inductive Problem where
  | builtin (failure : Failure)
  | thrown (value : Value)
  deriving Repr, DecidableEq

inductive Request where
  | adopt (value fn : Value)
  | defer (fn : Value)
  | use (value : Value)
  deriving Repr, DecidableEq, Lean.ToExpr

def Request.result : Request → Value
  | .adopt v _ | .use v => v
  | .defer _ => .undef

variable {S : Type}
abbrev Reply (S : Type) := Except Problem Value × State S

def callback (l : Lookup S) (h : State S) (x : Value) (make : ObjectId → Entry) :
    Selection S :=
  match x with
  | .object f =>
    if l.callable h f then (.normal (some (make f)),h) else (.typeError,h)
  | _ => (.typeError,h)

def prepare (l : Lookup S) (k : Kind) (r : Request) (h : State S) : Option (Selection S) :=
  match r with
  | .adopt v f => some (callback l h f (fun i => .adopt i v))
  | .defer f => some (callback l h f .defer)
  | .use v => select l k v h

def commit (k : Kind) (x : Value) (r : Request) : Selection S → Option (Reply S)
  | (.typeError,t) => some (.error (.builtin .typeError),t)
  | (.throwValue e,t) => some (.error (.thrown e),t)
  | (.normal none,t) => some (.ok r.result,t)
  | (.normal (some e),t) => do
    let (.ok (),u) ← push k x e t | none
    return (.ok r.result,u)

def register (l : Lookup S) (k : Kind) (x : Value) (r : Request) (h : State S) :
    Option (Reply S) :=
  match openStack k x h with
  | .error err => some (.error (.builtin err),h)
  | .ok _ => (prepare l k r h).bind (commit k x r)

variable {h t : State S} {k : Kind} {x : Value} {i : ObjectId} {entries : List Entry}
  {l : Lookup S} {r : Request}

theorem denied {err} (stop : openStack k x h = .error err)
    (l : Lookup S) (r : Request) :
    register l k x r h = some (.error (.builtin err),h) := by
  rw [register,stop]

theorem registered {e : Entry} {more : List Entry}
    (start : h.extra.stacks i = some (k,.pending entries))
    (ok : prepare l k r h = some (.normal (some e),t))
    (active : t.extra.stacks i = some (k,.pending more))
    (allowed : ¬(k = .sync ∧ e.asyncOnly)) :
    register l k (.object i) r h =
      some (.ok r.result,install i k (.pending (e :: more)) t) := by
  simp only [register,openStack,own start,ok,Option.bind_some,commit,
    (pushed active e allowed).1,Option.bind_eq_bind]
  rfl

theorem abrupt {err}
    (start : h.extra.stacks i = some (k,.pending entries))
    (threw : prepare l k r h = some (.throwValue err,t)) :
    register l k (.object i) r h = some (.error (.thrown err),t) := by
  simp only [register,openStack,own start,threw,Option.bind_some,commit]

theorem null_sync (start : h.extra.stacks i = some (.sync,.pending entries))
    (empty : x = .undef ∨ x = .primitive .null) (l : Lookup S) :
    register l .sync (.object i) (.use x) h = some (.ok x,h) := by
  rcases empty with rfl|rfl <;> simp only [register,openStack,own start] <;> rfl

theorem null_async (start : h.extra.stacks i = some (.async,.pending entries))
    (empty : x = .undef ∨ x = .primitive .null) (l : Lookup S) :
    register l .async (.object i) (.use x) h =
      some (.ok x,install i .async (.pending (.awaitOnly :: entries)) h) := by
  rcases empty with rfl|rfl <;>
    exact registered (l := l) (r := .use _) start rfl start (fun b => by cases b.1)

end JsProof.Objects.Resources
