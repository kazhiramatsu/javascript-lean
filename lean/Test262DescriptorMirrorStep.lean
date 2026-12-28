import Test262DescriptorMirrorObserve

set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorMirror
open Objects
open DescriptorScripts (Store V)

inductive Item where
  | regular (s : DescriptorScripts.Statement)
  | save (name : String) (q : Query)
  | expect (q : Query) (v : V)
  | throws (term : Term)
  deriving Repr, Lean.ToExpr

def reserve (h : Store) : Item → Store
  | .regular s => DescriptorScripts.declared h s
  | .save x _ => DescriptorScripts.reserve h x
  | _ => h

def start (items : List Item) := items.foldl reserve DescriptorScripts.fresh

def step (strict helper : Bool) (h : Store) : Item → Option Store
  | .regular s => DescriptorScripts.step strict helper h s
  | .save x q => do
    let (value,t) ← query h q
    return DescriptorScripts.bindName t x value
  | .expect q expected => do
    let (v,t) ← query h q
    guard (Test262.Properties.same v expected)
    return t
  | .throws term => fails h term

inductive Advances (strict helper : Bool) (h : Store) : Item → Store → Prop where
  | regular : DescriptorScripts.Acts strict helper h s t → Advances strict helper h (.regular s) t
  | save : Answered h q v t →
      Advances strict helper h (.save x q) (DescriptorScripts.bindName t x v)
  | expect : Answered h q v t → Advances strict helper h (.expect q v) t
  | throws : fails h term = some t → Advances strict helper h (.throws term) t

def run (strict helper : Bool) (w : Store) : List Item → Option Store
  | [] => some w
  | item :: rest => do run strict helper (← step strict helper w item) rest

inductive Steps (strict helper : Bool) : Store → List Item → Store → Prop where
  | done {w} : Steps strict helper w [] w
  | next {w u z a tail} : Advances strict helper w a u → Steps strict helper u tail z →
      Steps strict helper w (a::tail) z

variable {strict helper : Bool} {w z : Store} {item : Item} {p : List Item}

theorem step_iff : step strict helper w item = some z ↔ Advances strict helper w item z := by
  constructor
  · intro ok
    cases item with
    | regular s => exact .regular (DescriptorScripts.step_iff.mp ok)
    | save name q =>
      rw [step] at ok
      obtain ⟨⟨_,_⟩,ran,eq⟩ := Assign.bind_some_iff.mp ok
      cases eq
      exact .save (query_iff.mp ran)
    | expect q v =>
      rw [step] at ok
      obtain ⟨⟨seen,t⟩,ran,tail⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨same,eq⟩ := DescriptorScripts.guard_then.mp tail
      cases eq
      cases (Test262.Properties.same_iff seen v).mp same
      exact .expect (query_iff.mp ran)
    | throws term => exact .throws ok
  · intro ok
    cases ok with
    | regular ran => exact DescriptorScripts.step_iff.mpr ran
    | save seen => rw [step,query_iff.mpr seen]; rfl
    | expect seen =>
      rw [step,query_iff.mpr seen]
      exact DescriptorScripts.guard_then.mpr ⟨(Test262.Properties.same_iff ..).mpr rfl,rfl⟩
    | throws thrown => exact thrown

theorem run_iff : run strict helper w p = some z ↔ Steps strict helper w p z := by
  induction p generalizing w with
  | nil =>
    constructor
    · intro ok;cases ok;exact .done
    · intro ok;cases ok;rfl
  | cons c cs ih =>
    rw [run,Option.bind_eq_bind,Assign.bind_some_iff]
    constructor
    · rintro ⟨u,ran,tail⟩
      exact .next (step_iff.mp ran) (ih.mp tail)
    · intro ok
      cases ok with
      | next left right => exact ⟨_,step_iff.mpr left,ih.mpr right⟩

theorem Steps.unique {other} (a : Steps strict helper w p z) (b : Steps strict helper w p other) :
    z = other := Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

end JsProof.Test262.DescriptorMirror
