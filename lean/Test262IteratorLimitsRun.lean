import Test262IteratorLimitsArgs

/-! One array iterator and one hook object are shared across the
entire script. Throwing conversion and RangeError allocation both
leave the current state for the next assertion. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorLimits
open Objects Values
open GeneratorMeta (guarded)
open IteratorTrace (Memory data)
open IteratorPlan (Apply Method static_get)
open IteratorInputs (State dispatch Dispatched demand)

def invoke (site : Option Site) (i : ObjectId) (s : State) (m : Method) (q : Trial) :
    Option State := do
  let (v,t) ← evaluate site s q.arg
  guard (IteratorInputs.intrinsicAt t.heap i m)
  let out ← dispatch (context site) 4 m t.heap (.object i) v none
  guard (!(data out.2).invalid)
  guard (expect t q.want out)
  return {t with heap := out.2}

def Invoked (site : Option Site) (i : ObjectId) (s : State) (m : Method) (q : Trial) (z : State) :=
  ∃ v t out, evaluate site s q.arg = some (v,t) ∧
    Get (hooks site).call t.heap i (GeneratorMeta.key m.label) (.object i) t.heap.nodes.length
      (.normal (.object m.id),t.heap) ∧
    Dispatched (context site) 4 m t.heap (.object i) v none out ∧
    (data out.2).invalid = false ∧ Expected t q.want out ∧ z = {t with heap := out.2}

theorem invoked {site i s m q z} (ok : invoke site i s m q = some z) :
    Invoked site i s m q z := by
  obtain ⟨⟨v,t⟩,value,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,got,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨out,called,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,clean,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,seen,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  exact ⟨v,t,out,value,static_get (of_decide_eq_true (guarded got)) _,
    IteratorInputs.dispatched called,IteratorTrace.false_of_guard clean,expected (guarded seen),rfl⟩

def run (site : Option Site) (i : ObjectId) (m : Method) (s : State) : List Trial → Option State
  | [] => some s
  | q :: qs => do run site i m (← invoke site i s m q) qs

inductive Steps (site : Option Site) (i : ObjectId) (m : Method) :
    State → List Trial → State → Prop where
  | nil : Steps site i m s [] s
  | cons : Invoked site i s m q t → Steps site i m t qs u → Steps site i m s (q::qs) u

theorem steps {site i m s qs u} (ok : run site i m s qs = some u) : Steps site i m s qs u := by
  induction qs generalizing s with
  | nil => cases ok; exact .nil
  | cons q qs ih =>
    obtain ⟨t,called,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (invoked called) (ih rest)

structure Program where
  hook : Bool
  actions : List Apply
  trials : List Trial
  deriving Repr, Lean.ToExpr

def loop (p : Program) (site : Option Site) (i : ObjectId) (s : State) : List Apply → Option State
  | [] => some s
  | a::rest => do loop p site i (← run site i a.method s p.trials) rest

inductive Loop (p : Program) (site : Option Site) (i : ObjectId) :
    State → List Apply → State → Prop where
  | nil : Loop p site i s [] s
  | cons : Steps site i a.method s p.trials t → Loop p site i t rest u → Loop p site i s (a::rest) u

theorem looped {p site i s ms u} (ok : loop p site i s ms = some u) : Loop p site i s ms u := by
  induction ms generalizing s with
  | nil => cases ok; exact .nil
  | cons a rest ih =>
    obtain ⟨t,ran,tail⟩ := Assign.bind_some_iff.mp ok
    exact .cons (steps ran) (ih tail)

def execute (p : Program) : Option State := do
  let (.object i,h) := IteratorInputs.emptyIterator home | none
  let t ← IteratorLazy.methods h p.actions
  let (site,u) := prepare t p.hook
  loop p site i ⟨u,none,[]⟩ p.actions

def check (p : Program) := (execute p).isSome

def Verified (p : Program) :=
  ∃ i h t site u z,
    IteratorInputs.emptyIterator home = (.object i,h) ∧
    IteratorLazy.Methods h p.actions t ∧ prepare t p.hook = (site,u) ∧
    Loop p site i ⟨u,none,[]⟩ p.actions z

theorem verified {p} (ok : check p = true) : Verified p := by
  cases eq : execute p with
  | none => rw [check,eq] at ok; cases ok
  | some z =>
    unfold execute at eq
    cases setup : IteratorInputs.emptyIterator home with
    | mk v h =>
      rw [setup] at eq
      cases v with
      | object i =>
        obtain ⟨t,made,ran⟩ := Assign.bind_some_iff.mp eq
        exact ⟨i,h,t,_,_,z,setup,IteratorLazy.prepared made,rfl,looped ran⟩
      | _ => cases eq

end JsProof.Test262.IteratorLimits
