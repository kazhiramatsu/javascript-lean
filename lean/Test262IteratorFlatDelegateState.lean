import Test262IteratorFlatDelegateHost

/-! One private register per generator remembers its suspension
point. The delegated literal is evaluated only after the first
yield. A forwarded yield preserves the iterator result identity. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorFlatDelegate
open Objects Values
open GeneratorMeta (V guarded)
open IteratorTrace (Memory Cell Response arrayProto data sequence result)
open IteratorStream (arrayNext)
open YieldDelegate (Trace Phase Receipt transact transact_iff)

inductive Status where
  | entry (x : Number)
  | held (x : Number)
  | forwarding (iter : ObjectId)
  | done
  deriving Lean.ToExpr, Repr

def cells : Status → List Datum
  | .entry x => [.number x]
  | .held x => [.number x,.undef]
  | .forwarding i => [.big (.ofNat i)]
  | .done => []

def store (h : Memory) (self : ObjectId) (s : Status) := sequence h self (cells s)

def status (h : Memory) (self : ObjectId) : Option Status := do
  match ← (data h).sequences.lookup self with
  | [.number x] => return .entry x
  | [.number x,.undef] => return .held x
  | [.big (.ofNat i)] => return .forwarding i
  | [] => return .done
  | _ => none

theorem remembers (h : Memory) (self : ObjectId) (s : Status) :
    status (store h self s) self = some s := by
  have saved : (data (store h self s)).sequences.lookup self = some (cells s) := by
    change ((self,cells s)::(data h).sequences).lookup self = _
    rw [List.lookup_cons,show (self == self) = true from Nat.beq_refl _]
  unfold status
  rw [saved]
  cases s <;> rfl

def computed (x : Number) : List Nat → Option (List (Option V))
  | [] => some []
  | n::ns => do
    let y ← IteratorMapped.eval x (.add false n)
    return some (.primitive (.number y)) :: (← computed x ns)

def literal (h : Memory) (x : Number) (offsets : List Nat) : Option (ObjectId × Memory) := do
  let vs ← computed x offsets
  let o ← Arrays.literal (some arrayProto) vs
  return h.allocate o

theorem literal_fresh {h x offsets a t} (ok : literal h x offsets = some (a,t)) :
    ∃ vs o, computed x offsets = some vs ∧ Arrays.literal (some arrayProto) vs = some o ∧
      h.node a = none ∧ t.node a = some o := by
  obtain ⟨vs,computed_,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨o,formed,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  exact ⟨vs,o,computed_,formed,h.allocate_fresh o,h.node_allocate o⟩

def dispatch (self : ObjectId) (r : Receipt Memory) : Option Response :=
  match r.outcome with
  | .yield recd answer => do
    guard (decide (recd.captured = .object arrayNext))
    return (.normal (.object answer),store r.state self (.forwarding recd.iterator))
  | .normal _ => some (result (store r.state self .done) .undef true)
  | _ => none

def delegate (h : Memory) (self : ObjectId) (p : Phase) : Option Response := do
  dispatch self (← transact host h p)

inductive Delegated (h : Memory) (self : ObjectId) (p : Phase) : Response → Prop where
  | yieldValue : Trace host h p r → r.outcome = .yield ⟨i,.object arrayNext⟩ answer →
    Delegated h self p (.normal (.object answer),store r.state self (.forwarding i))
  | finish : Trace host h p r → r.outcome = .normal v →
    Delegated h self p (result (store r.state self .done) .undef true)

theorem delegated {h self p out} (ok : delegate h self p = some out) :
    Delegated h self p out := by
  obtain ⟨r,ran,step⟩ := Assign.bind_some_iff.mp ok
  unfold dispatch at step
  split at step
  next recd answer hit =>
    obtain ⟨_,test,eq⟩ := Assign.bind_some_iff.mp step
    cases eq
    refine .yieldValue (transact_iff.mp ran) ?_
    rw [hit]
    exact congrArg (fun f => YieldDelegate.Exit.yield ⟨recd.iterator,f⟩ answer)
      (of_decide_eq_true (guarded test))
  next hit => cases step; exact .finish (transact_iff.mp ran) hit
  · cases step

def forward (i : ObjectId) := YieldDelegate.resume ⟨i,.object arrayNext⟩ ⟨.next,.undef⟩

def next (offsets : List Nat) (h : Memory) (self : ObjectId) : Option Response := do
  match ← status h self with
  | .entry x => return result (store h self (.held x)) (.primitive (.number x)) false
  | .held x =>
    let (a,t) ← literal h x offsets
    delegate t self (.method a)
  | .forwarding iter => delegate h self (forward iter)
  | .done => return result h .undef true

theorem first (h self x offsets) :
    next offsets (store h self (.entry x)) self =
      some (result (store (store h self (.entry x)) self (.held x)) (.primitive (.number x)) false) := by
  rw [next,remembers];rfl

theorem resumes {h self i offsets out}
    (prior : status h self = some (.forwarding i)) (ran : next offsets h self = some out) :
    Delegated h self (forward i) out := by
  rw [next,prior] at ran
  exact delegated ran

theorem starts {h self x offsets out}
    (prior : status h self = some (.held x)) (ran : next offsets h self = some out) :
    ∃ a t, literal h x offsets = some (a,t) ∧ Delegated t self (.method a) out := by
  rw [next,prior] at ran
  change ((literal h x offsets).bind fun (a,t) => delegate t self (.method a)) = some out at ran
  obtain ⟨⟨a,t⟩,made,step⟩ := Assign.bind_some_iff.mp ran
  exact ⟨a,t,made,delegated step⟩

end JsProof.Test262.IteratorFlatDelegate
