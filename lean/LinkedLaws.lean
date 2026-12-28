import LinkedGraph

/-!
Derive the entry-point guarantee from the entire program inventory.
A negative call witness identifies both argument lists in a kernel-
checked execution, independently of how a candidate was found.
-/

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

namespace JsProof.Linked

variable {raw : String} {g other : Graph} {ts : List Ticket} {name : String}

theorem unique (one : Bound raw g) (two : Bound raw other) : g = other :=
  Except.ok.inj (one.source.symm.trans two.source)

theorem claims_iff (source : Bound raw g) (claims : Inventory g.program g.program ts) :
    Verified raw ↔ allProved ts = true := by
  constructor
  · rintro ⟨q,b,ok⟩
    cases unique source b
    exact (inventory_iff claims).mp ok
  · intro ok
    exact ⟨g,source,(inventory_iff claims).mpr ok⟩

private theorem member {xs : List String} {f : String → Bool}
    (all : xs.all f = true) (mem : name ∈ xs) : f name = true := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at all
    cases mem with
    | head => exact all.1
    | tail _ h => exact ih all.2 h

/-- No precondition beyond the declared arity and primitive argument
kinds is left to the caller of an entry point. Every reached call,
including dependency calls, satisfies the stronger callee contract. -/
def Public (g : Graph) :=
  ∀ id ∈ g.entryPoints, ∃ f, lookup g.program id = some f ∧
    ∀ args, Typed f args → Admits f args ∧ CallsRespect g.program (start f args) ∧
      ∃ out history, expected f args = some out ∧ Exec g.program (start f args) out history

theorem external (source : Bound raw g) (checked : Verified raw) : Public g := by
  obtain ⟨q,b,all⟩ := checked
  cases unique source b
  intro id mem
  have pre := member source.openInputs mem
  unfold unrestricted at pre
  cases hit : lookup g.program id with
  | none => rw [hit] at pre; cases pre
  | some f =>
    rw [hit] at pre
    have unconditional : f.pre = .lit (.boolean true) := by
      dsimp only at pre
      cases h : f.pre with
      | lit x =>
        rw [h] at pre
        cases x with
        | boolean b => cases b <;> first | rfl | cases pre
        | big => cases pre
      | _ => rw [h] at pre; cases pre
    refine ⟨f,rfl,?_⟩
    intro args typed
    have admitted : Admits f args := by
      refine ⟨typed,?_⟩
      rw [condition,unconditional]
      rfl
    obtain ⟨calls,out,history,post,ran,_⟩ :=
      (all f (List.mem_of_find?_eq_some hit)).2 args admitted
    exact ⟨admitted,calls,out,history,post,ran⟩

structure Violation where
  caller : String
  args : Args
  bound : Nat
  target : String
  actual : Args
  deriving Lean.ToExpr, Repr

def occurs (v : Violation) : History → Bool
  | [] => false
  | c::cs => decide (c.name = v.target ∧ c.args = v.actual) || occurs v cs

theorem seen {v : Violation} {tr : History} (ok : occurs v tr = true) :
    (⟨v.target,v.actual⟩ : Invocation) ∈ tr := by
  induction tr with
  | nil => cases ok
  | cons c tr ih =>
    obtain ⟨name,args⟩ := c
    rw [occurs,Bool.or_eq_true] at ok
    rcases ok with equal | rest
    · have h : name = v.target ∧ args = v.actual := of_decide_eq_true equal
      rw [h.1,h.2]
      exact .head _
    · exact .tail _ (ih rest)

structure Witness (p : Program) (v : Violation) (f target : Function)
    (out : Completion) (tr : History) : Prop where
  caller : lookup p v.caller = some f
  callee : lookup p v.target = some target
  admitted : Admits f v.args
  execution : run p v.bound (start f v.args) = .done out tr
  present : occurs v tr = true
  kinds : Typed target v.actual
  rejected : condition target v.actual = some false

def Violated (g : Graph) (v : Violation) :=
  ∃ f target out tr, Witness g.program v f target out tr

/-- Even a matching RangeError postcondition cannot excuse a call
that violated a required precondition. -/
theorem counterexample {v : Violation} (source : Bound raw g) (bad : Violated g v) :
    ¬ Verified raw := by
  rintro ⟨q,b,all⟩
  cases unique source b
  obtain ⟨f,target,out,tr,w⟩ := bad
  have ok := (all f (List.mem_of_find?_eq_some w.caller)).2 v.args w.admitted
  have allowed := ok.1 _ (sound w.execution) ⟨v.target,v.actual⟩ (seen w.present)
  change (match lookup g.program v.target with
    | none => False
    | some fn => Admits fn v.actual) at allowed
  rw [w.callee] at allowed
  have no : some false = some true := w.rejected.symm.trans (show Admits target v.actual from allowed).2
  cases no

inductive Evidence where
  | tickets (ts : List Ticket)
  | violation (v : Violation)
  deriving Lean.ToExpr, Repr

def Evidence.passed : Evidence → Bool
  | .tickets xs => allProved xs
  | .violation _ => false

def Checked (g : Graph) : Evidence → Prop
  | .tickets xs => Inventory g.program g.program xs
  | .violation v => Violated g v

theorem result {e : Evidence} (b : Bound raw g) (h : Checked g e) :
    Verified raw ↔ e.passed = true := by
  cases e with
  | tickets xs => exact claims_iff b h
  | violation v =>
    exact ⟨fun pass => False.elim (counterexample (v := v) b h pass),fun no => by cases no⟩

end JsProof.Linked
