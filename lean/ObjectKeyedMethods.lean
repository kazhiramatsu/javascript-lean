import ObjectKeyedInvariant

/-!
Operations after RequireInternalSlot. Strong and weak maps share a
full key/value entry. A set stores the canonical key itself as its
value. Unavailable methods have no transition. Missing weak keys can be
probed and deleted, but insertion of an ineligible key throws.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Keyed
open Values

structure Result where
  reply : Completion Value
  table : Table
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Request where
  | store (key value : Value)
  | get (key : Value)
  | has (key : Value)
  | remove (key : Value)
  | size
  | clear
  deriving Repr, DecidableEq, Lean.ToExpr

def Request.method (kind : Kind) : Request → Method
  | .store .. => if kind.paired then .set else .add
  | .get .. => .get
  | .has .. => .has
  | .remove .. => .delete
  | .size => .size
  | .clear => .clear

def recorded (kind : Kind) (k v : Value) := if kind.paired then v else k

def insert (reg : Registered) (kind : Kind) (id : ObjectId) (xs : Table) (key v : Value) :
    Result :=
  match keyFor reg kind key with
  | none => ⟨.typeError,xs⟩
  | some k => ⟨.normal (.object id),write k (recorded kind k v) xs⟩

def search (reg : Registered) (kind : Kind) (xs : Table) (key : Value) : Option Value :=
  (keyFor reg kind key).bind (fun k => lookup k xs)

def remove (reg : Registered) (kind : Kind) (xs : Table) (key : Value) : Result :=
  match keyFor reg kind key with
  | none => ⟨.normal (.primitive (.flag false)),xs⟩
  | some k => ⟨.normal (.primitive (.flag (lookup k xs).isSome)),erase k xs⟩

def run (reg : Registered) (kind : Kind) (id : ObjectId) (xs : Table) :
    Request → Option Result
  | .store k v => some (insert reg kind id xs k v)
  | .has k => some ⟨.normal (.primitive (.flag (search reg kind xs k).isSome)),xs⟩
  | .get k =>
    if kind.paired then some ⟨.normal ((search reg kind xs k).getD .undef),xs⟩ else none
  | .remove k => some (remove reg kind xs k)
  | .size =>
    if kind.weak then none else some ⟨.normal (.primitive (.number (.ofNat (size xs)))),xs⟩
  | .clear => if kind.weak then none else some ⟨.normal .undef,clear xs⟩

inductive Executes (reg : Registered) (kind : Kind) (id : ObjectId) (xs : Table) :
    Request → Result → Prop
  | invalid : keyFor reg kind k = none → Executes reg kind id xs (.store k v) ⟨.typeError,xs⟩
  | stored : keyFor reg kind k = some j →
      Executes reg kind id xs (.store k v)
        ⟨.normal (.object id),write j (recorded kind j v) xs⟩
  | has : search reg kind xs k = o →
      Executes reg kind id xs (.has k) ⟨.normal (.primitive (.flag o.isSome)),xs⟩
  | get : kind.paired = true → search reg kind xs k = o →
      Executes reg kind id xs (.get k) ⟨.normal (o.getD .undef),xs⟩
  | missing : keyFor reg kind k = none →
      Executes reg kind id xs (.remove k) ⟨.normal (.primitive (.flag false)),xs⟩
  | erased : keyFor reg kind k = some j → lookup j xs = o →
      Executes reg kind id xs (.remove k) ⟨.normal (.primitive (.flag o.isSome)),erase j xs⟩
  | size : kind.weak = false →
      Executes reg kind id xs .size ⟨.normal (.primitive (.number (.ofNat (Keyed.size xs)))),xs⟩
  | cleared : kind.weak = false →
      Executes reg kind id xs .clear ⟨.normal .undef,clear xs⟩

variable {reg : Registered} {kind : Kind} {xs : Table} {k j v : Value} {id : ObjectId}
  {req : Request} {res : Result}

theorem run_iff : run reg kind id xs req = some res ↔ Executes reg kind id xs req res := by
  constructor
  · intro ok
    cases req with
    | store k v =>
      rw [run,insert] at ok
      split at ok
      next invalid => cases ok; exact .invalid invalid
      next hit => cases ok;exact .stored hit
    | has k => cases ok;exact .has rfl
    | get k =>
      rw [run] at ok
      split at ok
      next paired => cases ok;exact .get paired rfl
      cases ok
    | remove k =>
      rw [run,remove] at ok
      split at ok
      next invalid => cases ok;exact .missing invalid
      next hit => cases ok;exact .erased hit rfl
    | size =>
      cases strong : kind.weak with
      | false => rw [run,strong] at ok;cases ok;exact .size strong
      | true => rw [run,strong] at ok;cases ok
    | clear =>
      cases strong : kind.weak with
      | false => rw [run,strong] at ok;cases ok;exact .cleared strong
      | true => rw [run,strong] at ok;cases ok
  · intro ok
    cases ok with
    | invalid no | stored no => rw [run,insert,no]
    | has hit => rw [run,hit]
    | get paired hit => rw [run,hit,paired];rfl
    | missing no => rw [run,remove,no]
    | erased yes hit => rw [run,remove,yes];dsimp only;rw [hit]
    | size strong | cleared strong => rw [run,strong];rfl

theorem Executes.deterministic {r : Result} (a : Executes reg kind id xs req res)
    (b : Executes reg kind id xs req r) : res = r :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

theorem Executes.preserves (ok : Executes reg kind id xs req res)
    (valid : Valid reg kind xs) : Valid reg kind res.table := by
  cases ok with
  | stored yes =>
    exact valid.write ⟨key_fixed yes,fun set => by rw [recorded,set];rfl⟩
  | erased _ _ => exact valid.erase _
  | cleared _ => exact valid_clear _ _ _
  | _ => exact valid

theorem store_observed (hit : keyFor reg kind k = some j) (id : ObjectId) (xs : Table)
    (v : Value) :
    (insert reg kind id xs k v).reply = .normal (.object id) ∧
    search reg kind (insert reg kind id xs k v).table k = some (recorded kind j v) := by
  rw [insert,search,hit]
  exact ⟨rfl,lookup_write _ _ _⟩

theorem ineligible (weak : kind.weak = true) (no : eligible reg k = false)
    (id : ObjectId) (xs : Table) (v : Value) :
    insert reg kind id xs k v = ⟨.typeError,xs⟩ ∧
    search reg kind xs k = none ∧ remove reg kind xs k = ⟨.normal (.primitive (.flag false)),xs⟩ := by
  have rejected : keyFor reg kind k = none := by rw [keyFor,allowed,weak,no];rfl
  rw [insert,search,remove,rejected]
  exact ⟨rfl,rfl,rfl⟩

theorem erased_absent (valid : Valid reg kind xs) (k : Value) :
    search reg kind (remove reg kind xs k).table k = none := by
  rw [search,remove]
  cases e : keyFor reg kind k with
  | none => rfl
  | some key => exact valid.absent key

end JsProof.Objects.Keyed
