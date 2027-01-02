import FlowKeyedSchedule
import FlowLinearOptional
import ObjectKeyedInsertLaws

/-!
ECMA-262 2026 Map and WeakMap insertion. A failed slot check is
a branch that yields a rejection, not a blocked machine. Weak key
eligibility precedes the computed callback check and key lookup.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedInsertion
open Objects Flow.Linear
open Objects.Keyed (Table)
open Objects.Keyed.Insert (Methods Owner Request Response Phase Decision)
open KeyedGate (Trace)
variable {S : Type} {s t : S} {ops : Methods S}
  {q : Request} {i : ObjectId} {o : Owner} {xs : Table} {k v : Objects.Value}
  {r : Response S}


def target (ops : Methods S) (o : Owner) (recv : Objects.Value) :
    Code S (Option (ObjectId × Table)) :=
  match recv with
  | .object id => .read fun s =>
    match ops.table s id with
    | none => .done none
    | some (b,xs) => if b = o.kind then .done (some (id,xs)) else .done none
  | _ => .done none

theorem target_eq (ops : Methods S) (o : Owner) (recv : Objects.Value) (s : S) :
    effect (target ops o recv) s = some (Keyed.Insert.locate ops s o recv,s) := by
  cases recv with
  | object id =>
    rw [target,effect,Keyed.Insert.locate]
    cases ops.table s id with
    | none => rfl
    | some pair =>
      rcases pair with ⟨b,xs⟩
      dsimp only [Bind.bind,Option.bind]
      by_cases eq : b = o.kind
      · rw [ite_eq_left eq,decide_eq_true eq];rfl
      · rw [ite_eq_right eq,decide_eq_false eq];rfl
  | _ => rfl

def callback (ops : Methods S) (q : Request) (k : Objects.Value) : Code S Decision :=
  .read fun s =>
  if Keyed.Insert.usable ops s q then .done (.use k) else .done (.fail .callback)

def check (ops : Methods S) (q : Request) : Code S Decision :=
  match q.owner with
  | .map => callback ops q (Keyed.canonical q.key)
  | .weakMap => .read fun s =>
    if Keyed.eligible (ops.reg s) q.key then callback ops q q.key
    else .done (.fail .weakKey)

theorem check_eq (ops : Methods S) (q : Request) (s : S) :
    effect (check ops q) s = some (Keyed.Insert.validate ops s q,s) := by
  unfold check Keyed.Insert.validate
  cases q.owner with
  | map =>
    dsimp only [callback,effect]
    cases Keyed.Insert.usable ops s q <;> rfl
  | weakMap =>
    dsimp only [effect]
    cases Keyed.eligible (ops.reg s) q.key with
    | false => rfl
    | true =>
      change effect (callback ops q q.key) s = _
      rw [callback,effect]
      cases Keyed.Insert.usable ops s q <;> rfl

abbrev Result := Phase × Objects.Completion Objects.Value

def splitResult (r : Response S) : Result × S := ((r.phase,r.result),r.store)

theorem split_iff {x : Option (Response S)} :
    x.map splitResult = some (splitResult r) ↔ x = some r := by
  cases x with
  | none => exact ⟨(fun bad => nomatch bad),fun bad => nomatch bad⟩
  | some z =>
    cases z; cases r
    constructor <;> intro eq <;> cases eq <;> rfl

def commit (ops : Methods S) (o : Owner) (i : ObjectId) (xs : Table)
    (k v : Objects.Value) (phase : Phase) : Code S Result :=
  .read fun s => .write (ops.save s i o.kind (Keyed.write k v xs)) (.done (phase,.normal v))

theorem commit_eq (ops : Methods S) (o : Owner) (i : ObjectId) (xs : Table)
    (k v : Objects.Value) (phase : Phase) (s : S) :
    effect (commit ops o i xs k v phase) s =
      some (splitResult (Keyed.Insert.commit ops s o i xs k v phase)) := rfl

end JsProof.Test262.KeyedInsertion
