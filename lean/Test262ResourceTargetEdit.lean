import Test262ResourceTargetCall

/-! No type restriction is placed on the result of the prototype
getter by the constructor model. Here the Script writes non-object
values and we derive the fallback rule for every accepted write. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3800000
namespace JsProof.Test262.ResourceNewTarget
open Objects ResourceStack
open GeneratorMeta (V key ascii num flag str)
open ResourcePromise (World)

def nonObject : V → Bool
  | .object _ => false
  | _ => true

def Target.ordinary (target : Target) (k : Family) : Target := {target with apply := calls k}

def replace (k : Family) (target : Target) (e : Edit) (s : Machine) : Option Machine := do
  guard (load k s.heap 2 "newTarget" = some (.object target.id))
  let (v,t) ← scalar k s e.value
  guard (nonObject v)
  let u ← write k t.heap target.id "prototype" v
  let h ← arguments k u "newTarget" target.id
  guard (load k h target.id "prototype" = some v)
  let w ← construct k h (target.ordinary k) e.want
  return {t with heap := w}

structure Changed (k : Family) (target : Target) (e : Edit) (s z : Machine) : Prop where
  change : Reads k s.heap 2 "newTarget" (.object target.id) ∧
    ∃ v t u h, scalar k s e.value = some (v,t) ∧ (∀ i, v ≠ .object i) ∧
      Objects.Set (calls k) t.heap target.id (key "prototype") v (.object target.id) 1 (.normal true,u) ∧
      arguments k u "newTarget" target.id = some h ∧ Reads k h target.id "prototype" v ∧
      (let p := defaultProto target.location
       let (j,w) := Resources.create k p h
       h.node j = none ∧ w.node j = some {prototype := some p} ∧
       w.extra.stacks j = some (k,.pending []) ∧
       publish k j w e.want = some z.heap ∧ z.nextSymbol = t.nextSymbol)

theorem changed {k target e s z} (ok : replace k target e s = some z) : Changed k target e s z := by
  obtain ⟨_,r,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨v,t⟩,a,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,primitive,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨u,w,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨h,b,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,read,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨out,c,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  have notObject : ∀ i, v ≠ .object i := by
    intro i eq
    have no := gate.mp primitive
    rw [eq] at no
    cases no
  have access : Reads k h target.id "prototype" v := load_iff.mp (gate.mp read)
  let op := (target.ordinary k).ops h
  have slot : op.realm target.id = some target.location := ite_eq_left rfl
  have run := Resources.defaulted (op := op) access notObject slot k defaultProto
  have ⟨free,node,internal,_⟩ := Resources.allocated h k (defaultProto target.location) []
  refine ⟨load_iff.mp (gate.mp r),v,t,u,h,a,notObject,written w,b,access,free,node,internal,?_,rfl⟩
  unfold construct at c
  change Resources.construct op k defaultProto (some (target.ordinary k).id) h = _ at run
  dsimp only [op] at run
  rw [run] at c
  exact c

def run : Family → Target → List Edit → Machine → Option Machine
  | _,_,[],s => some s
  | k,f,e::es,s => (replace k f e s).bind (run k f es)

inductive Trace (k : Family) (target : Target) : List Edit → Machine → Machine → Prop where
  | done : Trace k target [] s s
  | next : Changed k target e s t → Trace k target es t u → Trace k target (e :: es) s u

theorem traced {k f es s u} (ok : run k f es s = some u) : Trace k f es s u := by
  induction es generalizing s with
  | nil => cases ok; exact .done
  | cons e es ih =>
    obtain ⟨t,one,rest⟩ := Assign.bind_some_iff.mp ok
    exact .next (changed one) (ih rest)

def edits (k : Family) (remote : Bool) (xs : List Edit) : Option World := do
  let (f,s) ← beginEdits k remote
  return (← run k f xs s).heap

theorem edited {k remote xs h} (ok : edits k remote xs = some h) :
    ∃ f s t, beginEdits k remote = some (f,s) ∧
      defaultProto f.location = (if remote then 41 else 4) ∧ Trace k f xs s t ∧ h = t.heap := by
  obtain ⟨⟨f,s⟩,init,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨t,r,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  obtain ⟨target,m,entry,_,fallback,_⟩ := origin k remote
  rw [init] at entry
  cases entry
  exact ⟨f,s,t,init,fallback,traced r,rfl⟩

end JsProof.Test262.ResourceNewTarget
