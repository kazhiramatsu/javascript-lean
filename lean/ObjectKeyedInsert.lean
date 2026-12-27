import ObjectKeyedMethods

/-!
ECMA-262 2026 §§24.1.3.7–8 and 24.3.3.4–5, after evaluation of
the receiver and both arguments. These operations are deliberately
separate from the ECMA-262 2025 method set. Callback evaluation can
replace the entire store. A normal return requires another read of
the receiver's slot. An abrupt return retains all callback effects.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Keyed
open Values

namespace Insert
inductive Owner where
  | map
  | weakMap
  deriving Repr, DecidableEq, Lean.ToExpr

def Owner.kind : Owner → Kind
  | .map => .map
  | .weakMap => .weakMap

inductive Op where
  | direct
  | computed
  deriving Repr, DecidableEq, Lean.ToExpr

def Op.label : Op → String
  | .direct => "getOrInsert"
  | .computed => "getOrInsertComputed"

structure Request where
  owner : Owner
  op : Op
  receiver : Value
  key : Value
  argument : Value
  deriving Repr, Lean.ToExpr

structure Methods (S : Type) where
  table : S → ObjectId → Option (Kind × Table)
  save : S → ObjectId → Kind → Table → S
  reg : S → Registered
  callable : S → Value → Bool
  call : S → Value → Value → List Value → Option (Completion Value × S)

inductive Failure where
  | receiver
  | weakKey
  | callback
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Phase where
  | rejected (why : Failure)
  | hit
  | direct
  | abrupt
  | append
  | replace
  deriving Repr, DecidableEq, Lean.ToExpr

structure Response (S : Type) where
  phase : Phase
  result : Completion Value
  store : S

inductive Decision where
  | fail (why : Failure)
  | use (key : Value)
  deriving Repr, DecidableEq, Lean.ToExpr

variable {S : Type}

def usable (ops : Methods S) (s : S) (q : Request) : Bool :=
  match q.op with
  | .direct => true
  | .computed => ops.callable s q.argument

def validate (ops : Methods S) (s : S) (q : Request) : Decision :=
  match q.owner with
  | .map =>
    if usable ops s q then .use (canonical q.key) else .fail .callback
  | .weakMap =>
    if eligible (ops.reg s) q.key then
      if usable ops s q then .use q.key else .fail .callback
    else .fail .weakKey

def locate (ops : Methods S) (s : S) (o : Owner) : Value → Option (ObjectId × Table)
  | .object i => do
    let (b,xs) ← ops.table s i
    guard (decide (b = o.kind))
    return (i,xs)
  | _ => none

def error (s : S) (why : Failure) : Response S :=
  ⟨.rejected why,.typeError,s⟩

def commit (ops : Methods S) (s : S) (o : Owner) (i : ObjectId) (xs : Table)
    (k v : Value) (phase : Phase) : Response S :=
  ⟨phase,.normal v,ops.save s i o.kind (write k v xs)⟩

def after (ops : Methods S) (s : S) (o : Owner) (i : ObjectId)
    (k : Value) : Completion Value → Option (Response S)
  | .normal v => do
    let (b,xs) ← ops.table s i
    guard (decide (b = o.kind))
    let phase := if (lookup k xs).isSome then Phase.replace else .append
    return commit ops s o i xs k v phase
  | .typeError => some ⟨.abrupt,.typeError,s⟩
  | .throwValue e => some ⟨.abrupt,.throwValue e,s⟩

def miss (ops : Methods S) (s : S) (q : Request) (i : ObjectId) (xs : Table)
    (k : Value) : Option (Response S) :=
  match q.op with
  | .direct => some (commit ops s q.owner i xs k q.argument .direct)
  | .computed => do
    let (r,t) ← ops.call s q.argument .undef [k]
    after ops t q.owner i k r

def run (ops : Methods S) (s : S) (q : Request) : Option (Response S) :=
  match locate ops s q.owner q.receiver with
  | none => some (error s .receiver)
  | some (i,xs) =>
    match validate ops s q with
    | .fail why => some (error s why)
    | .use k =>
      match lookup k xs with
      | some v => some ⟨.hit,.normal v,s⟩
      | none => miss ops s q i xs k

end Insert

end JsProof.Objects.Keyed
