import Test262ClassBindingsEnvironment

/-!
Allocate declarative cells, retain the outer closures, then evaluate the
heritage. Closure creation does not read the uninitialized name. A direct
read before initialization is instead a ReferenceError.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassBindings
open Values Objects

def EarlyRead.outer (p : EarlyRead) : State :=
  match p.form with
  | .assigned x => ({} : State).put x (.scalar .undef)
  | .grouped | .declaration => {}

def EarlyRead.result (p : EarlyRead) : Option Answer :=
  (p.outer.fresh (some p.name)).get .inside p.parent

theorem early_iff {p : EarlyRead} : p.result = some .referenceError ↔ p.parent = p.name := by
  constructor
  · intro thrown
    rw [EarlyRead.result,State.get] at thrown
    split at thrown
    · rename_i same
      change decide (p.parent = p.name) = true at same
      exact of_decide_eq_true same
    · obtain ⟨_,_,bad⟩ := Defaults.splitBind thrown; cases bad
  · intro same
    rw [EarlyRead.result,same]
    exact (temporal_dead_zone p.outer p.name .constructor).1

def Initial.valueOf : Initial → V
  | .value v => .scalar v
  | .capture p => .closure ⟨.outside,p⟩
  | .parent k v => .parent k v
  | .harness => .errorObject

def placeholders : List Post → Entries
  | [] => []
  | .alias x _::rest => (x,.scalar .undef)::placeholders rest
  | _::rest => placeholders rest

def Definition.base (d : Definition) : State :=
  let pre := d.before.map (fun init => (init.name,init.init.valueOf))
  let name := match d.form with
    | .declared _ => []
    | .assigned x _ => [(x,V.scalar .undef)]
  {globals := pre ++ name ++ placeholders d.after}

def Stamp.install (a : Stamp) (s : State) : Option State := do
  guard (!s.captured .inside a.name)
  s.bind a.name (.closure ⟨.inside,a.probe⟩)

def Heritage.eval (s : State) : Heritage → Option State
  | .absent => some s
  | .closures a b => do
    let first ← a.install s
    b.install first
  | .parent x => do
    let .value (.parent k v) ← s.get .inside x | none
    return {s with inherited := some (k,v)}

inductive Entered (s : State) : Heritage → State → Prop where
  | base : Entered s .absent s
  | closures {a b : Stamp} : a.install s = some next → b.install next = some t →
      Entered s (.closures a b) t
  | parent : s.get .inside x = some (.value (.parent k v)) →
      Entered s (.parent x) {s with inherited := some (k,v)}

theorem entered {s h t} (ok : Heritage.eval s h = some t) : Entered s h t := by
  cases h with
  | absent => cases ok; exact .base
  | closures a b =>
    rw [Heritage.eval] at ok
    obtain ⟨_,first,second⟩ := Defaults.splitBind ok
    exact .closures first second
  | parent x =>
    rw [Heritage.eval] at ok
    obtain ⟨_,read,ok⟩ := Defaults.splitBind ok
    split at ok
    · cases ok; exact .parent read
    · cases ok

theorem stamped {a : Stamp} {s t} (ok : a.install s = some t) :
    t = s.put a.name (.closure ⟨.inside,a.probe⟩) ∧
    t.outside a.name = some (.closure ⟨.inside,a.probe⟩) := by
  rw [Stamp.install] at ok
  obtain ⟨_,_,written⟩ := Defaults.splitBind ok
  obtain ⟨_,_,same,found⟩ := bound written
  exact ⟨same,found⟩

theorem Entered.names {s h t} (ok : Entered s h t) :
    t.inner = s.inner ∧ t.ready = s.ready := by
  cases ok with
  | base | parent => exact ⟨rfl,rfl⟩
  | closures first second =>
    rw [(stamped second).1,(stamped first).1]
    exact ⟨rfl,rfl⟩

def methodTable : List Element → List (String × Closure)
  | [] => []
  | .method k p :: rest => (k,⟨.inside,p⟩) :: methodTable rest
  | _ :: rest => methodTable rest

def Definition.start (d : Definition) := d.base.fresh d.form.inner

def Definition.initialize (d : Definition) (s : State) : State :=
  {s.initialize with methods := methodTable d.members}

def Definition.prepare (d : Definition) : Option State := do
  let extended ← d.heritage.eval d.start
  return d.initialize extended

def Prepared (d : Definition) (s : State) : Prop :=
  ∃ extended, Entered d.start d.heritage extended ∧
    s = d.initialize extended ∧ extended.ready = false ∧
    s.inner = d.form.inner ∧ s.ready = true ∧ s.methods = methodTable d.members

theorem prepared {d : Definition} {s} (ok : d.prepare = some s) : Prepared d s := by
  rw [Definition.prepare] at ok
  obtain ⟨extended,hit,ok⟩ := Defaults.splitBind ok
  cases ok
  have before := entered hit
  exact ⟨_,before,rfl,before.names.2,before.names.1,rfl,rfl⟩
end JsProof.Test262.ClassBindings
