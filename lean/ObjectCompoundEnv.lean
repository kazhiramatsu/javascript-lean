import ObjectCompoundOrder
import ObjectRules

/-!
A single mutable binding through ordinary object and declarative
environment records. The embedding supplies the cells for one name.
A global object part is an object record without with semantics.
The abstract chain is searched only once during the assignment.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Compound.Env
open Values

inductive Record where
  | object (id : ObjectId) (withScope : Bool)
  | frame (id : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Context (S : Type) where
  name : Text
  strict : Bool
  unscopables : SymbolId
  calls : Calls S
  load : Heap S → Nat → Option Value
  store : Heap S → Nat → Value → Option (Outcome S Unit)
  referenceError : Heap S → Value × Heap S

variable {S A : Type}

def missing (c : Context S) (h : Heap S) : Option (Outcome S A) :=
  let (error,t) := c.referenceError h
  some (.throwValue error,t)

def visible (c : Context S) (h : Heap S) (id : ObjectId) : Option (Outcome S Bool) :=
  chain (get c.calls h id (.symbol c.unscopables) (.object id) h.nodes.length) fun mask t =>
    match mask with
    | .object i =>
      chain (get c.calls t i (.string c.name) mask t.nodes.length) fun blocked u =>
        some (.normal (!Properties.truthy blocked),u)
    | _ => some (.normal true,t)

def has (c : Context S) (h : Heap S) : Record → Option (Outcome S Bool)
  | .frame i => some (.normal (c.load h i).isSome,h)
  | .object i withScope => do
    let found ← search h i (.string c.name) h.nodes.length
    if !found.isSome then return (.normal false,h)
    if withScope then return ← visible c h i
    return (.normal true,h)

def resolve (c : Context S) (h : Heap S) : List Record → Option (Outcome S (Option Record))
  | [] => some (.normal none,h)
  | first::rest => chain (has c h first) fun hit t =>
      if hit then some (.normal (some first),t) else resolve c t rest

def getBinding (c : Context S) (h : Heap S) (i : ObjectId) : Option (Outcome S Value) := do
  let found ← search h i (.string c.name) h.nodes.length
  if found.isSome then return ← get c.calls h i (.string c.name) (.object i) h.nodes.length
  if c.strict then return ← missing c h
  return (.normal .undef,h)

def read (c : Context S) (h : Heap S) : Option Record → Option (Outcome S (Record × Value))
  | none => missing c h
  | some (.frame i) => do return (.normal (.frame i,← c.load h i),h)
  | some (.object i w) => chain (getBinding c h i) fun v t =>
      some (.normal (.object i w,v),t)

def putBinding (c : Context S) (h : Heap S) (i : ObjectId) (v : Value) :
    Option (Outcome S Unit) := do
  let found ← search h i (.string c.name) h.nodes.length
  if !found.isSome && c.strict then return ← missing c h
  (set c.calls h i (.string c.name) v (.object i) h.nodes.length).map (setResult c.strict)

def write (c : Context S) (h : Heap S) (r : Record) (v : Value) : Option (Outcome S Unit) :=
  match r with
  | .frame i => c.store h i v
  | .object i _ => putBinding c h i v

def actions (c : Context S) (scope : List Record)
    (rhs : Heap S → Option Text → Option (Outcome S Value))
    (apply : Heap S → Binary → Value → Value → Option (Outcome S Value))
    (anonymous : Bool := false) : Actions S (Option Record) Record where
  resolve h := resolve c h scope
  read := read c
  identifier _ := some c.name
  anonymous := anonymous
  rhs := rhs
  apply := apply
  write := write c

inductive Resolves (c : Context S) : Heap S → List Record → Outcome S (Option Record) → Prop where
  | absent : Resolves c h [] (.normal none,h)
  | failed : has c h r = some (.typeError,t) → Resolves c h (r::rest) (.typeError,t)
  | thrown : has c h r = some (.throwValue e,t) → Resolves c h (r::rest) (.throwValue e,t)
  | found : has c h r = some (.normal true,t) → Resolves c h (r::rest) (.normal (some r),t)
  | next : has c h r = some (.normal false,t) → Resolves c t rest out →
      Resolves c h (r::rest) out

variable {h t u : Heap S} {c : Context S} {scope : List Record} {i : ObjectId}
  {r : Record} {v : Value}

theorem resolve_iff {out : Outcome S (Option Record)} :
    resolve c h scope = some out ↔ Resolves c h scope out := by
  constructor
  · induction scope generalizing h with
    | nil => intro ok; cases ok; exact .absent
    | cons r rest ih =>
      rw [resolve]
      intro ok
      cases hit : has c h r with
      | none => rw [hit] at ok; cases ok
      | some pair =>
        rw [hit] at ok
        obtain ⟨result,x⟩ := pair
        cases result with
        | typeError => cases ok; exact .failed hit
        | throwValue => cases ok; exact .thrown hit
        | normal b =>
          cases b with
          | true => cases ok; exact .found hit
          | false => exact .next hit (ih ok)
  · intro proof
    induction proof with
    | absent => rfl
    | failed no | thrown no | found no => rw [resolve,no]; rfl
    | next no _ ih => rw [resolve,no]; exact ih

theorem retained {source : Option Record}
    (ok : read c h source = some (.normal (r,v),t)) : source = some r := by
  cases source with
  | none =>
    change missing c h = _ at ok
    rw [missing] at ok
    cases ok
  | some owner =>
    cases owner with
    | frame id =>
      rw [read] at ok
      cases found : c.load h id <;> rw [found] at ok <;> cases ok
      rfl
    | object id w =>
      rw [read] at ok
      cases hit : getBinding c h id with
      | none => rw [hit] at ok; cases ok
      | some pair =>
        obtain ⟨result,x⟩ := pair
        rw [hit] at ok
        cases result <;> cases ok
        rfl

theorem strict_deleted (strict : c.strict = true)
    (gone : Search h i (.string c.name) h.nodes.length none) :
    putBinding c h i v = missing c h := by
  rw [putBinding,gone.run,strict]
  cases hit : missing (A := Unit) c h <;> rfl

theorem sloppy_deleted (sloppy : c.strict = false)
    (gone : Search h i (.string c.name) h.nodes.length none) :
    putBinding c h i v =
      (set c.calls h i (.string c.name) v (.object i) h.nodes.length).map (setResult false) := by
  rw [putBinding,gone.run,sloppy]
  rfl

theorem binary_owner {rhs apply} {op : Binary} {anonymous : Bool}
    (ran : Executes (actions c scope rhs apply anonymous) (.binary op) h (.normal v,t)) :
    ∃ owner resolved old afterRead right afterRhs beforeWrite,
      Resolves c h scope (.normal (some owner),resolved) ∧
      read c resolved (some owner) = some (.normal (owner,old),afterRead) ∧
      rhs afterRead none = some (.normal right,afterRhs) ∧
      apply afterRhs op old right = some (.normal v,beforeWrite) ∧
      write c beforeWrite owner v = some (.normal (),t) := by
  obtain ⟨source,x,owner,old,y,right,z,w,left,get,eval,result,set⟩ := binary_success ran
  have eq := retained (c := c) get
  cases eq
  exact ⟨_,_,_,_,_,_,_,resolve_iff.mp left,get,eval,result,set⟩

end JsProof.Objects.Compound.Env
