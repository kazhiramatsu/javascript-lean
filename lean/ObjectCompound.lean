import ObjectToDescriptor

/-!
Compound and logical assignment, ECMA-262 (2025) §§6.2.5 and 13.15.2.
L denotes the reference produced by the left-hand side. R denotes
that same reference after GetValue, including any converted property
key. No continuation can resolve the left-hand side a second time.
The concrete environment, getter, RHS, conversion and setter actions
are specified by each embedding. Absence means unsupported.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Compound
open Values

inductive Binary where
  | exp | mul | div | mod | add | sub | shl | shr | ushr | band | bxor | bor
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Operator where
  | binary (op : Binary)
  | and | or | nullish
  deriving Repr, DecidableEq, Lean.ToExpr

def Operator.skip (v : Value) : Operator → Bool
  | .binary _ => false
  | .and => !Properties.truthy v
  | .or => Properties.truthy v
  | .nullish =>
    match v with
    | .primitive .null | .primitive .undef => false
    | _ => true

structure Actions (S L R : Type) where
  resolve : Heap S → Option (Outcome S L)
  read : Heap S → L → Option (Outcome S (R × Value))
  identifier : R → Option Text := fun _ => none
  anonymous : Bool := false
  rhs : Heap S → Option Text → Option (Outcome S Value)
  apply : Heap S → Binary → Value → Value → Option (Outcome S Value)
  write : Heap S → R → Value → Option (Outcome S Unit)

variable {S L R A B : Type}

def name (a : Actions S L R) (r : R) : Operator → Option Text
  | .binary _ => none
  | _ => if a.anonymous then a.identifier r else none

def chain (first : Option (Outcome S A)) (thenDo : A → Heap S → Option (Outcome S B)) :
    Option (Outcome S B) := first.bind fun step => step.bind thenDo

inductive Flow (first : Option (Outcome S A)) (next : A → Heap S → Outcome S B → Prop) :
    Outcome S B → Prop where
  | failed : first = some (.typeError,t) → Flow first next (.typeError,t)
  | thrown : first = some (.throwValue e,t) → Flow first next (.throwValue e,t)
  | normal : first = some (.normal x,t) → next x t out → Flow first next out

theorem chain_iff {first : Option (Outcome S A)}
    {thenDo : A → Heap S → Option (Outcome S B)}
    {next : A → Heap S → Outcome S B → Prop} {out : Outcome S B}
    (spec : ∀ x t result, thenDo x t = some result ↔ next x t result) :
    chain first thenDo = some out ↔ Flow first next out := by
  constructor
  · intro ok
    cases first with
    | none => cases ok
    | some step =>
      obtain ⟨v,t⟩ := step
      cases v with
      | normal x => exact .normal rfl ((spec x t out).mp ok)
      | typeError => cases ok; exact .failed rfl
      | throwValue => cases ok; exact .thrown rfl
  · intro p
    cases p with
    | failed h | thrown h => rw [h]; rfl
    | normal h rest => rw [h]; exact (spec _ _ _).mpr rest

variable (a : Actions S L R) (op : Operator)

def store (h : Heap S) (r : R) (value : Value) : Option (Outcome S Value) :=
  chain (a.write h r value) fun _ t => some (.normal value,t)

def update (h : Heap S) (r : R) (old right : Value) : Option (Outcome S Value) :=
  match op with
  | .binary b => chain (a.apply h b old right) fun result t => store a t r result
  | _ => store a h r right

def proceed (h : Heap S) (r : R) (old : Value) : Option (Outcome S Value) :=
  if op.skip old then some (.normal old,h)
  else chain (a.rhs h (name a r op)) fun right t => update a op t r old right

def run (h : Heap S) : Option (Outcome S Value) :=
  chain (a.resolve h) fun left t =>
    chain (a.read t left) fun pair u => proceed a op u pair.1 pair.2

def Stored (h : Heap S) (r : R) (value : Value) : Outcome S Value → Prop :=
  Flow (a.write h r value) fun _ t out => (.normal value,t) = out

def Updated (h : Heap S) (r : R) (old right : Value) : Outcome S Value → Prop :=
  match op with
  | .binary b => Flow (a.apply h b old right) fun result t => Stored a t r result
  | _ => Stored a h r right

inductive Continued (h : Heap S) (r : R) (old : Value) : Outcome S Value → Prop where
  | short : op.skip old = true → Continued h r old (.normal old,h)
  | eval : op.skip old = false →
      Flow (a.rhs h (name a r op)) (fun right t => Updated a op t r old right) out →
      Continued h r old out

def Executes (h : Heap S) : Outcome S Value → Prop :=
  Flow (a.resolve h) fun left t =>
    Flow (a.read t left) fun pair u => Continued a op u pair.1 pair.2

variable {a op} {h t u : Heap S} {left : L} {r : R} {old right value : Value}
  {out other : Outcome S Value}

theorem store_iff : store a h r value = some out ↔ Stored a h r value out :=
  chain_iff fun _ _ _ => Option.some.injEq _ _ |>.to_iff

theorem update_iff : update a op h r old right = some out ↔ Updated a op h r old right out := by
  cases op with
  | binary => exact chain_iff fun _ _ _ => store_iff
  | _ => exact store_iff

theorem proceed_iff : proceed a op h r old = some out ↔ Continued a op h r old out := by
  rw [proceed]
  constructor
  · intro ok
    split at ok
    next skip => cases ok; exact .short skip
    next no =>
      exact .eval (Bool.eq_false_iff.mpr no) ((chain_iff fun _ _ _ => update_iff).mp ok)
  · intro p
    cases p with
    | short skip => rw [skip]; rfl
    | eval no rest => rw [no]; exact (chain_iff fun _ _ _ => update_iff).mpr rest

theorem run_iff : run a op h = some out ↔ Executes a op h out :=
  chain_iff fun _ _ _ => chain_iff fun _ _ _ => proceed_iff

theorem Executes.unique (p : Executes a op h out) (q : Executes a op h other) :
    out = other := Option.some.inj ((run_iff.mpr p).symm.trans (run_iff.mpr q))

theorem short_circuit (resolved : a.resolve h = some (.normal left,t))
    (got : a.read t left = some (.normal (r,old),u)) (short : op.skip old = true) :
    run a op h = some (.normal old,u) :=
  run_iff.mpr (.normal resolved (.normal got (.short short)))

theorem no_rhs_after_throw {err : Value}
    (resolved : a.resolve h = some (.normal left,t))
    (got : a.read t left = some (.throwValue err,u)) :
    run a op h = some (.throwValue err,u) :=
  run_iff.mpr (.normal resolved (.thrown got))

theorem abrupt_rhs {err : Value} {s : Heap S}
    (resolved : a.resolve h = some (.normal left,t))
    (got : a.read t left = some (.normal (r,old),u)) (proceeding : op.skip old = false)
    (failed : a.rhs u (name a r op) = some (.throwValue err,s)) :
    run a op h = some (.throwValue err,s) :=
  run_iff.mpr (.normal resolved (.normal got (.eval proceeding (.thrown failed))))

theorem binary_success {b : Binary}
    (ok : Executes a (.binary b) h (.normal value,t)) :
    ∃ l x ref before y arg z w,
      a.resolve h = some (.normal l,x) ∧ a.read x l = some (.normal (ref,before),y) ∧
      a.rhs y none = some (.normal arg,z) ∧ a.apply z b before arg = some (.normal value,w) ∧
      a.write w ref value = some (.normal (),t) := by
  cases ok with
  | normal resolved get =>
    cases get with
    | normal read rest =>
      cases rest with
      | short skip => cases skip
      | eval _ rhs =>
        cases rhs with
        | normal right op =>
          cases op with
          | normal applied stored =>
            cases stored with
            | normal write result =>
              cases result
              exact ⟨_,_,_,_,_,_,_,_,resolved,read,right,applied,write⟩

end JsProof.Objects.Compound
