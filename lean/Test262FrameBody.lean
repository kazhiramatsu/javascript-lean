import Test262FrameValues

/-! Function bodies are structured control flow with no implicit calls.
Assignments update existing outer bindings. The ordinary arguments
projection is unchanged on both paths. A bare return exits a sequence. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.FrameScripts
open Objects Values ArrayCallback

def prototypeKey : Key := .string (Assignments.ascii "prototype")

def constructorPrototype (h : Realm) : Option ObjectId := do
  let .object i ← lookup h "foo" | none
  let .object j ← read h i prototypeKey | none
  return j

def allocate (h : Realm) (o : Object) : V × Realm :=
  let (i,t) := h.allocate o
  (.object i,t)

def Allocation.eval (h : Realm) : Allocation → Option (V × Realm)
  | .branded kind => some (allocate h {prototype := some kind.prototype})
  | .routine arity => some (allocate h (CallbackScripts.routine arity))
  | .plain expr => lifted h (expr.eval (project h))
  | .child => do return allocate h {prototype := some (← constructorPrototype h)}

def ResultExpr.eval (f : Frame) (h : Realm) : ResultExpr → Option (V × Realm)
  | .empty => some (.undef,h)
  | .value expr => do return (← expr.eval f h,h)
  | .fresh kind => kind.eval h

def update (f : Frame) (h : Realm) (name : String) (v : V) : Option Realm := do
  guard (!(f.params.contains name) && (lookup h name).isSome)
  return bindName h name v

def increment (f : Frame) (h : Realm) (name : String) : Option Realm := do
  let .primitive (.number n) ← f.lookup h name | none
  let x ← CallbackScripts.exactAdd n (.ofNat 1)
  update f h name (.primitive (.number x))

abbrev Flow := Option V

def Body.eval (f : Frame) (h : Realm) : Body → Option (Flow × Realm)
  | .skip => some (none,h)
  | .assign name expr => do return (none,← update f h name (← expr.eval f h))
  | .increment name => do return (none,← FrameScripts.increment f h name)
  | .finish result => (result.eval f h).map fun (v,t) => (some v,t)
  | .branch expr yes no => do
    let value ← expr.eval f h
    if truth value then yes.eval f h else no.eval f h
  | .seq first rest => do
    let (flow,t) ← first.eval f h
    match flow with
    | none => rest.eval f t
    | some v => return (some v,t)

inductive Runs (f : Frame) : Realm → Body → Flow → Realm → Prop
  | skip : Runs f h .skip none h
  | assign : Formula.eval f h expr = some v → update f h name v = some t →
      Runs f h (.assign name expr) none t
  | increment : FrameScripts.increment f h name = some t → Runs f h (.increment name) none t
  | finish : ResultExpr.eval f h result = some (v,t) → Runs f h (.finish result) (some v) t
  | yes : Formula.eval f h expr = some v → truth v = true → Runs f h yes flow t →
      Runs f h (.branch expr yes no) flow t
  | no : Formula.eval f h expr = some v → truth v = false → Runs f h no flow t →
      Runs f h (.branch expr yes no) flow t
  | next : Runs f h first none u → Runs f u rest flow t →
      Runs f h (.seq first rest) flow t
  | exit : Runs f h first (some v) t → Runs f h (.seq first rest) (some v) t

variable {f : Frame} {h t : Realm} {code : Body} {flow : Flow}

theorem Runs.result (steps : Runs f h code flow t) : code.eval f h = some (flow,t) := by
  induction steps with
  | skip => rfl
  | assign seen stored => rw [Body.eval,seen]; simp only [Bind.bind,Option.bind,stored]; rfl
  | increment stored => rw [Body.eval,stored]; rfl
  | finish seen => rw [Body.eval,seen]; rfl
  | yes seen branch _ ih => rw [Body.eval,seen]; simp only [Bind.bind,Option.bind,branch,ite_true,ih]
  | no seen branch _ ih => rw [Body.eval,seen]; simp only [Bind.bind,Option.bind,branch,Bool.false_eq_true,ite_false,ih]
  | next _ _ left right => rw [Body.eval,left]; exact right
  | exit _ ih => rw [Body.eval,ih]; rfl

theorem eval_iff : code.eval f h = some (flow,t) ↔ Runs f h code flow t := by
  refine ⟨?_,Runs.result⟩
  intro done
  induction code generalizing h t flow with
  | skip => cases done; exact .skip
  | assign name expr =>
    rw [Body.eval] at done
    obtain ⟨v,hit,rest⟩ := Assign.bind_some_iff.mp done
    obtain ⟨u,stored,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq; exact .assign hit stored
  | increment name =>
    rw [Body.eval] at done
    obtain ⟨u,stored,eq⟩ := Assign.bind_some_iff.mp done
    cases eq; exact .increment stored
  | finish result =>
    rw [Body.eval] at done
    obtain ⟨⟨v,u⟩,hit,eq⟩ := Assign.map_some done
    cases eq; exact .finish hit
  | branch expr yes no ih₁ ih₂ =>
    rw [Body.eval] at done
    obtain ⟨v,hit,after⟩ := Assign.bind_some_iff.mp done
    cases branch : truth v with
    | true => rw [ite_eq_left branch] at after; exact .yes hit branch (ih₁ after)
    | false => rw [branch] at after; exact .no hit branch (ih₂ after)
  | seq first rest ih₁ ih₂ =>
    rw [Body.eval] at done
    obtain ⟨⟨pending,u⟩,ran,after⟩ := Assign.bind_some_iff.mp done
    cases pending with
    | none => exact .next (ih₁ ran) (ih₂ after)
    | some v => cases after; exact .exit (ih₁ ran)

theorem Runs.deterministic {other : Flow} {u : Realm}
    (a : Runs f h code flow t) (b : Runs f h code other u) :
    (flow,t) = (other,u) := Option.some.inj (a.result.symm.trans b.result)

end JsProof.Test262.FrameScripts
