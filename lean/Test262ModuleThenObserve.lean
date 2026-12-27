import Test262ModuleThenLink

/-!
Each successful assertion follows an actual namespace [[Get]]. A call
can overwrite its own exported binding, a distinct closure can update
the global callback's captured cell, and an await continuation can write
its module's lexical variable directly. Stop at the first failed assertion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleThen
open Values

open Objects

structure View where
  world : World
  comparisons : Nat := 0
  count : Nat := 0
  deriving Repr

abbrev Answer := Option (ModuleLive.V × World)

def use (r : Request) (w : World) (value : ModuleLive.V) : Access → Answer
  | .read => some (value,w)
  | .name => do
    let .value v ← ModuleLive.member r.db w.locals "name" value | none
    return (v,w)
  | .call how => do
    let .callable site _ kind := value | none
    let (.value result,locals) ← ModuleLive.invoke w.locals site kind how | none
    return (result,{w with locals})

def query (r : Request) (w : World) (key : String) (op : Access) : Answer := do
  let .value v ← ModuleLive.member r.db w.locals key r.ns | none
  use r w v op

def effect (r : Request) (s : View) : Action → Option View
  | .count => some {s with count := s.count+1}
  | .invoke key => do
    let world ← ModuleGlobal.step ModuleGlobal.standard r.db r.name s.world
      (.call (.direct .helper) key)
    return {s with world}
  | .write x d => do
    let locals ← ModuleLive.normal (ModuleLive.setValue s.world.locals ⟨r.name,x⟩ (.scalar d))
    return {s with world := {s.world with locals}}
  | .observe .. => none

def record (s : View) (w : World) := {s with world := w, comparisons := s.comparisons+1}

def inspect (r : Request) (s : View) (a : Action) : Option (View × Bool) := do
  match a with
  | .observe key op expected =>
    let (v,w) ← query r s.world key op
    return (record s w,v.same (.scalar expected))
  | _ => return (← effect r s a,true)

def process (r : Request) : List Action → View → Option (View × Bool)
  | [],s => some (s,true)
  | a :: rest,s => do
    let (t,b) ← inspect r s a
    if b then process r rest t else return (t,false)

inductive Processes (r : Request) : List Action → View → View → Bool → Prop where
  | done : Processes r [] s s true
  | failure : inspect r s a = some (mid,false) → Processes r (a :: rest) s mid false
  | next : inspect r s a = some (mid,true) → Processes r rest mid last ok →
      Processes r (a :: rest) s last ok

theorem processed {r body s last ok} (h : process r body s = some (last,ok)) :
    Processes r body s last ok := by
  induction body generalizing s with
  | nil => cases h; exact .done
  | cons a rest ih =>
    rw [process] at h
    obtain ⟨⟨mid,b⟩,step,h⟩ := Assign.bind_some_iff.mp h
    cases b
    · cases h; exact .failure step
    · exact .next step (ih h)

theorem Processes.result {r body s last ok} (h : Processes r body s last ok) :
    process r body s = some (last,ok) := by
  induction h with
  | done => rfl
  | failure i => rw [process,i]; rfl
  | next i _ ih => rw [process,i]; exact ih

theorem successful_assertion {r s key op expected t}
    (ok : inspect r s (.observe key op expected) = some (t,true)) :
    ∃ w, query r s.world key op = some (.scalar expected,w) ∧ t = record s w := by
  unfold inspect at ok
  obtain ⟨⟨v,w⟩,result,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨eq,same⟩ := Prod.mk.inj (Option.some.inj ok)
  cases v with
  | scalar d =>
    cases (Harness.same_iff d expected).mp same
    exact ⟨w,result,eq.symm⟩
  | _ => contradiction

end JsProof.Test262.ModuleThen
