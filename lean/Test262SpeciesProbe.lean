import Test262SpeciesProbeProgram
import Test262SpeciesEditClass

/-! The check consists of sufficient conditions. Every accepted
program has a trace for the actual species algorithms, the exact
exception assertion and any subsequent counter assertion. Each
Source judgment is tied to the full token stream and Script mode. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SpeciesProbes
open Objects

def call (name : String) (c : Counter) (m : SpeciesScripts.Method) : SpeciesScripts.Call :=
  ⟨m,.name name,false,some (.named c.callback)⟩

def Counter.test (c : Counter) (n : Nat) : SpeciesEdits.Statement :=
  .common (.assertValue (.same c.name (.constant (.whole false n))))

def Action.statements (name : String) (fault : SpeciesScripts.Fault) :
    Action → List SpeciesEdits.Statement
  | .map c n => [.common (.throws fault (call name c .map)),c.test n]
  | .filter c n => [.common (.throws fault (call name c .filter)),c.test n]
  | .edit m => [.throws fault ⟨m,.name name,false,[]⟩]

variable {h : Realm} {source candidate : ObjectId} {x : Values.Number}
  {name : String} {p : Program}

theorem Invalid.no_slot (bad : Invalid h source candidate x) :
    ¬ SpeciesEdits.HasConstruct h candidate := by
  intro slot
  have present := SpeciesEdits.slot_iff.mpr slot
  rw [bad.absent] at present
  cases present

theorem Invalid.available (bad : Invalid h source candidate x) :
    SpeciesEdits.available h source false = true := by
  have yes := bad.array
  rw [SpeciesScripts.isArray] at yes
  rw [SpeciesEdits.available]
  cases alive : SpeciesScripts.resolve h source with
  | none => rw [alive] at yes; cases yes
  | some slot =>
    rw [alive] at yes
    cases slot with
    | none => cases yes
    | some id =>
      obtain ⟨_,rest⟩ := DescriptorScripts.guard_then.mp yes
      cases array : h.extra.arrays.contains id with
      | false => rw [array] at rest;cases rest
      | true =>
        change (h.extra.arrays.contains id || _) = true
        rw [array]
        rfl

theorem Invalid.input (bad : Invalid h source candidate x)
    (found : SpeciesScripts.objectNamed h name = some source)
    {c : Counter} {cb : V} (seen : SpeciesScripts.lookup h c.callback = some cb)
    (m : SpeciesScripts.Method) : (call name c m).input h = some (source,some cb,h) := by
  rw [SpeciesScripts.Call.input]
  refine Assign.bind_some_iff.mpr ⟨source,found,?_⟩
  dsimp only [call]
  rw [bad.array]
  dsimp only [Bind.bind,Option.bind]
  rw [SpeciesScripts.Initializer.eval,seen]
  rfl

theorem callback_value {c : Counter}
    (ready : (SpeciesScripts.lookup h c.callback).any (SpeciesScripts.callable h) = true) :
    ∃ cb, SpeciesScripts.lookup h c.callback = some cb ∧ SpeciesScripts.callable h cb = true := by
  cases hit : SpeciesScripts.lookup h c.callback with
  | none => rw [hit] at ready;cases ready
  | some cb => rw [hit] at ready;exact ⟨_,rfl,ready⟩

theorem Invalid.trace (bad : Invalid h source candidate x)
    (found : SpeciesScripts.objectNamed h name = some source)
    (a : Action) (kind : SpeciesScripts.Fault)
    (ready : a.ready h = true) (fault : SpeciesScripts.matchesError h kind .typeError = true)
    (observed : a.post h = some true) :
    SpeciesEdits.Sequence h (a.statements name kind) h := by
  cases a with
  | edit m =>
    have invoked : SpeciesEdits.Called h ⟨m,.name name,false,[]⟩ (.typeError,h) :=
      ⟨SpeciesEdits.installed m,source,[],h,found,bad.available,.empty,bad.edit m⟩
    exact .more (b := h) ⟨_,invoked,fault⟩ .empty
  | map c n =>
    obtain ⟨cb,seen,valid⟩ := callback_value (c := c) ready
    have invoked : SpeciesScripts.Called h (call name c .map) (.typeError,h) :=
      ⟨SpeciesScripts.installed .map,_,_,_,bad.input found seen .map,
        _,bad.map valid,Nat.zero_le _,rfl⟩
    exact .more (b := h) ⟨_,invoked,fault⟩ (.more (b := h) ⟨observed,rfl⟩ .empty)
  | filter c n =>
    obtain ⟨cb,seen,valid⟩ := callback_value (c := c) ready
    have invoked : SpeciesScripts.Called h (call name c .filter) (.typeError,h) :=
      ⟨SpeciesScripts.installed .filter,_,_,_,bad.input found seen .filter,
        _,bad.filter valid,Nat.zero_le _,rfl⟩
    exact .more (b := h) ⟨_,invoked,fault⟩ (.more (b := h) ⟨observed,rfl⟩ .empty)

theorem Runs.trace (ok : Runs p h) :
    SpeciesEdits.Sequence h (p.action.statements p.source p.fault) h := by
  obtain ⟨source,x,found,cert⟩ := ok.input
  exact (invalid cert).trace found p.action p.fault ok.ready ok.fault ok.observed

theorem Runs.shared (ok : Runs p h) :
    p.queried.resolve initial = some p.queried.native.id ∧
    SpeciesScripts.callable h (.object p.queried.native.id) = true ∧
    ¬ SpeciesEdits.HasConstruct h p.queried.native.id ∧
    ∃ source, SpeciesScripts.objectNamed h p.source = some source ∧
      ∀ n, ArraySpecies.Creates SpeciesScripts.species h source n (.typeError,h) := by
  obtain ⟨source,x,found,cert⟩ := ok.input
  have bad := invalid cert
  exact ⟨identity _,bad.callable,bad.no_slot,source,found,bad.reject⟩

theorem Runs.expected (ok : Runs p h) : p.answer = false ∧ p.fault = .typeError :=
  ⟨Constructors.helper_exact ok.helper,of_decide_eq_true ok.fault⟩

theorem Runs.assertion (ok : Runs p h) :
    ∃ actual, Constructors.HelperReturns (.method p.queried.native.method) actual ∧
      Harness.Returns (some true) (.flag actual) (.flag p.answer) :=
  ⟨_,ok.helper,.sameValue ((Harness.same_iff _ _).mpr rfl)⟩

theorem incorrect (wrong : p.answer ≠ false ∨ p.fault ≠ .typeError) : check p = false := by
  cases seen : check p with
  | false => rfl
  | true =>
    obtain ⟨_,_,ok⟩ := check_iff.mp seen
    exact False.elim (wrong.elim (fun no => no ok.expected.1) (fun no => no ok.expected.2))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p h, LexedWith (AccessorScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ valid p = true ∧
    Constructors.Binds (Properties.standard "Number") ["Number",p.queried.native.name]
      p.queried.native.method ∧ p.queried.resolve initial = some p.queried.native.id ∧
    (∃ actual, Constructors.HelperReturns (.method p.queried.native.method) actual ∧
      Harness.Returns (some true) (.flag actual) (.flag p.answer)) ∧
    Assigned p h ∧ SpeciesScripts.callable h (.object p.queried.native.id) = true ∧
    ¬ SpeciesEdits.HasConstruct h p.queried.native.id ∧
    SpeciesEdits.Sequence h (p.action.statements p.source p.fault) h

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : AccessorScan.lexCut a b body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨closed,h,ran⟩ := check_iff.mp ok
  exact ⟨a,b,ts,p,h,lexedWith _ bind comment tokens strict,parsed,closed,(standard _).2,
    ran.shared.1,ran.assertion,ran.assignment,ran.shared.2.1,ran.shared.2.2.1,ran.trace⟩

end JsProof.Test262.SpeciesProbes
