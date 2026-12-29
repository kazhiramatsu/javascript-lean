import Test262DescriptorCallbacksObserve

set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorCallbacks
open Objects
open DescriptorScripts (Store State V)

def reserve (h : Store) : Statement → Store
  | .method x _ | .init x _ => DescriptorScripts.reserve h x
  | _ => h

def initial (p : List Statement) : World := ⟨p.foldl reserve DescriptorScripts.fresh,[]⟩

def step (w : World) : Statement → Option World
  | .init x e => do
    let (v,t) ← DescriptorScripts.checkValue w.heap e
    return ⟨DescriptorScripts.bindName t x v,w.methods⟩
  | .method x m => do
    let (fn,u) ← allocate w m
    return ⟨DescriptorScripts.bindName u.heap x (.object fn),u.methods⟩
  | .install d => install w d
  | .write x k e => assign w x k e
  | .check e => do
    let (.primitive (.flag true),t) ← observe w.methods w.heap e | none
    return ⟨t,w.methods⟩
  | .same negate left right => do
    let (a,t) ← observe w.methods w.heap left
    let (b,u) ← observe w.methods t right
    guard (Test262.Properties.same a b != negate)
    return ⟨u,w.methods⟩

def Step (w : World) (stmt : Statement) (r : World) : Prop :=
  match stmt with
  | .init x e => ∃ v t, DescriptorScripts.checkValue w.heap e = some (v,t) ∧
      r = ⟨DescriptorScripts.bindName t x v,w.methods⟩
  | .method x m => ∃ fn u, allocate w m = some (fn,u) ∧
      r = ⟨DescriptorScripts.bindName u.heap x (.object fn),u.methods⟩
  | .install d => Installed w d r
  | .write x k e => Assigned w x k e r
  | .check e => ∃ t, Observed w.methods w.heap (.primitive (.flag true)) t e ∧
      r = ⟨t,w.methods⟩
  | .same negate left right => ∃ a t b u, Observed w.methods w.heap a t left ∧
      Observed w.methods t b u right ∧ (Test262.Properties.same a b != negate) = true ∧
      r = ⟨u,w.methods⟩

theorem step_iff {h t : World} {stmt : Statement} : step h stmt = some t ↔ Step h stmt t := by
  cases stmt with
  | install => exact installed_iff
  | write => exact assigned_iff
  | init x e =>
    constructor
    · intro ok
      obtain ⟨⟨v,u⟩,got,eq⟩ := Assign.bind_some_iff.mp ok
      cases eq
      exact ⟨v,u,got,rfl⟩
    · rintro ⟨v,u,got,rfl⟩
      exact Assign.bind_some_iff.mpr ⟨(v,u),got,rfl⟩
  | method x m =>
    rw [step]
    constructor
    · intro ok
      obtain ⟨⟨f,u⟩,made,eq⟩ := Assign.bind_some_iff.mp ok
      cases eq
      exact ⟨f,u,made,rfl⟩
    · rintro ⟨f,u,made,rfl⟩
      exact Assign.bind_some_iff.mpr ⟨(f,u),made,rfl⟩
  | check e =>
    constructor
    · intro ok
      obtain ⟨⟨v,u⟩,got,eq⟩ := Assign.bind_some_iff.mp ok
      cases v with
      | primitive d =>
        cases d with
        | flag b =>
          cases b <;> cases eq
          exact ⟨u,observe_iff.mp got,rfl⟩
        | _ => cases eq
      | _ => cases eq
    · rintro ⟨u,got,rfl⟩
      exact Assign.bind_some_iff.mpr ⟨(.primitive (.flag true),u),observe_iff.mpr got,rfl⟩
  | same neg left right =>
    constructor
    · intro ok
      obtain ⟨⟨a,s⟩,actual,more⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨⟨b,u⟩,expected,last⟩ := Assign.bind_some_iff.mp more
      obtain ⟨pass,eq⟩ := DescriptorScripts.guard_then.mp last
      cases eq
      exact ⟨a,s,b,u,observe_iff.mp actual,observe_iff.mp expected,pass,rfl⟩
    · rintro ⟨a,s,b,u,actual,expected,pass,rfl⟩
      exact Assign.bind_some_iff.mpr ⟨(a,s),observe_iff.mpr actual,Assign.bind_some_iff.mpr
        ⟨(b,u),observe_iff.mpr expected,DescriptorScripts.guard_then.mpr ⟨pass,rfl⟩⟩⟩

def observation : Statement → Bool
  | .same .. | .check .. => true
  | _ => false

def installation : Statement → Bool
  | .install .. => true
  | _ => false

def run : World → List Statement → Option World
  | h,[] => some h
  | h,c::cs => do run (← step h c) cs

inductive Steps : World → List Statement → World → Prop where
  | nil : Steps h [] h
  | more : Step h c t → Steps t cs u → Steps h (c::cs) u

theorem run_iff {h t : World} {p : List Statement} :
    run h p = some t ↔ Steps h p t := by
  induction p generalizing h with
  | nil =>
    constructor
    · intro ok;cases ok;exact .nil
    · intro ok;cases ok;rfl
  | cons c cs ih =>
    constructor
    · intro ok
      obtain ⟨u,first,rest⟩ := Assign.bind_some_iff.mp ok
      exact .more (step_iff.mp first) (ih.mp rest)
    · intro ok
      cases ok with
      | more first rest => exact Assign.bind_some_iff.mpr ⟨_,step_iff.mpr first,ih.mpr rest⟩

end JsProof.Test262.DescriptorCallbacks
