import Test262AsyncYieldIdentifierMachine

/-!
Observer checks retain actual argument values from source. The object observer requires own symbol data and counts enumerable string keys independently.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncYieldIdentifier
open GeneratorMeta (key num Store)

inductive Layout where
  | named | anonymous | method | declaration
  deriving DecidableEq

/-- The local identifier is admitted only inside the ordinary function.
The same spelling at the call site is a yield expression. -/
inductive Position where
  | nested | operand
  deriving DecidableEq

def bindingAllowed (strict : Bool) (whereAt : Position) : Bool :=
  !strict && decide (whereAt = .nested)

theorem binding_iff (strict : Bool) (whereAt : Position) :
    bindingAllowed strict whereAt = true ↔ strict = false ∧ whereAt = .nested := by
  cases strict <;> cases whereAt <;> decide

structure Fields where
  x : Nat
  y : Nat
  z : Nat
  a : Nat
  b : Nat
  s : Nat
  length : Nat

def Fields.check (f : Fields) (h : Store) : Bool := (h.node 0).any fun o =>
  decide (o.own (key "x") = some (.fresh (num f.x)) ∧
    o.own (key "y") = some (.fresh (num f.y)) ∧
    o.own (key "z") = some (.fresh (num f.z)) ∧
    o.own (key "a") = some (.fresh (num f.a)) ∧
    o.own (key "b") = some (.fresh (num f.b)) ∧
    o.own sym = some (.fresh (num f.s)) ∧
    (o.own sym).isSome = true ∧
    (enumerableStrings o).length = f.length)

inductive Check where
  | undefined (done : Bool)
  | number (done : Bool) (v : Nat)
  | object (done : Bool) (values : Fields)

def Check.agrees (h : Store) (r : Reply) : Check → Bool
  | .undefined b => r.done == b && r.value.same undef
  | .number b n => r.done == b && r.value.same (numeral n)
  | .object b f => r.done == b && r.value.same (.object 0) && f.check h

structure Program where
  layout : Layout
  asynchronous : Bool
  body : Body
  first : Option Check
  last : Check
  calls : Nat

def Program.valid (p : Program) : Bool :=
  match p.body, p.first, p.last with
  | .simple _, some (.undefined _), .number _ _ => true
  | .copies _, none, .object _ _ => true
  | _, _, _ => false

def atIndex : Nat → List Reply → Option Reply
  | _, [] => none
  | 0, r :: _ => some r
  | i+1, _ :: rs => atIndex i rs

def inspect (c : Cursor) (rs : List Reply) (i : Nat) (q : Check) : Bool :=
  (atIndex i rs).any fun r => q.agrees c.heap r

def compareSync (p : Program) (c : Cursor) (rs : List Reply) : Bool :=
  p.valid &&
  ((p.first.map (inspect c rs 0)).getD true) &&
  inspect c rs (rs.length-1) p.last &&
  decide (c.count = p.calls)

/-- The first observer, if any, sees only a primitive undefined and a
Boolean flag. No assertion may mutate generator data. The whole
synchronous client therefore accepts exactly when this list does. -/
def sync (p : Program) : Bool :=
  (drive p.body.initial [] p.body.inputs).any fun (c,rs) => compareSync p c rs

def Observed (p : Program) : Prop :=
  ∃ c rs, drive p.body.initial [] p.body.inputs = some (c,rs) ∧
    compareSync p c rs = true

theorem sync_iff (p : Program) : sync p = true ↔ Observed p := by
  unfold sync Observed
  rw [complete]
  constructor
  · exact fun ok => ⟨_,_,rfl,ok⟩
  · rintro ⟨c,rs,eq,h⟩
    cases eq
    exact h

theorem observation {p : Program} (h : Observed p) :
    compareSync p p.body.final p.body.outputs = true ∧ p.calls = 1 := by
  obtain ⟨c,rs,steps,accept⟩ := h
  rw [complete] at steps
  cases steps
  refine ⟨accept,?_⟩
  rw [compareSync,Bool.and_eq_true] at accept
  have eq := (of_decide_eq_true accept.2).symm
  exact eq.trans (by cases p.body <;> rfl)

end JsProof.Test262.AsyncYieldIdentifier
