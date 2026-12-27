import Test262LiveRun

/-!
An extension retains the unmodified link and dependency order. A successful
lookup identifies an original program, including the statements absent
from its link-time projection. The evaluator threads one state through
all reachable modules and stops at the first unsupported action.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleEffects
open ModuleLive

structure Model (Program Action World : Type) where
  project : Program → UnitSource
  body : Program → List Action
  start : Env → World
  step : Modules.Table → String → World → Action → Option World

variable {Program Action World : Type} (m : Model Program Action World)

def projected (us : List Program) : Graph := us.map m.project

def actionsFor (src : UnitSource) : List Program → Option (List Action)
  | [] => none
  | u::us =>
    if src.name = (m.project u).name ∧ src.code = (m.project u).code then some (m.body u)
    else actionsFor src us

theorem located {src us code} (h : actionsFor m src us = some code) :
    ∃ u, u ∈ us ∧ m.project u = src ∧ code = m.body u := by
  induction us with
  | nil => cases h
  | cons u us ih =>
    rw [actionsFor] at h
    by_cases same : src.name = (m.project u).name ∧ src.code = (m.project u).code
    · rw [ite_eq_left same] at h
      cases h
      refine ⟨u,.head _,?_,rfl⟩
      generalize m.project u = p at same ⊢
      cases src
      cases p
      obtain ⟨hn,hb⟩ := same
      dsimp only at hn hb
      rw [hn,hb]
    · rw [ite_eq_right same] at h
      obtain ⟨v,member,p,c⟩ := ih h
      exact ⟨v,.tail _ member,p,c⟩

def execute (us : List Program) (db : Modules.Table)
    (s : World) (src : UnitSource) : Option World := do
  let code ← actionsFor m src us
  code.foldlM (m.step db src.name) s

def run (us : List Program) (db : Modules.Table) (s : World)
    (sorted : Graph) : Option World :=
  sorted.foldlM (execute m us db) s

inductive Steps (db : Modules.Table) (owner : String) :
    World → List Action → World → Prop where
  | done : Steps db owner s [] s
  | next : m.step db owner s a = some mid → Steps db owner mid rest last →
      Steps db owner s (a::rest) last

inductive Runs (us : List Program) (db : Modules.Table) :
    World → Graph → World → Prop where
  | done : Runs us db s [] s
  | next : actionsFor m src us = some code → Steps m db src.name s code mid →
      Runs us db mid rest last → Runs us db s (src::rest) last

theorem steps {db owner s last} {code : List Action}
    (ok : code.foldlM (m.step db owner) s = some last) :
    Steps m db owner s code last := by
  induction code generalizing s with
  | nil => cases ok; exact .done
  | cons a rest ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid,head,tail⟩ := Objects.Assign.bind_some_iff.mp ok
    exact .next head (ih tail)

theorem runs {us db s sorted last} (ok : run m us db s sorted = some last) :
    Runs m us db s sorted last := by
  unfold run at ok
  induction sorted generalizing s with
  | nil => cases ok; exact .done
  | cons src rest ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid,head,tail⟩ := Objects.Assign.bind_some_iff.mp ok
    unfold execute at head
    obtain ⟨code,found,executed⟩ := Objects.Assign.bind_some_iff.mp head
    exact .next found (steps m executed) (ih tail)

theorem Steps.result {db owner s code last} (h : Steps m db owner s code last) :
    code.foldlM (m.step db owner) s = some last := by
  induction h with
  | done => rfl
  | next head _ ih =>
    rw [List.foldlM_cons]
    exact Objects.Assign.bind_some_iff.mpr ⟨_,head,ih⟩

theorem Runs.result {us db s sorted last} (h : Runs m us db s sorted last) :
    run m us db s sorted = some last := by
  unfold run
  induction h with
  | done => rfl
  | next found head _ ih =>
    rw [List.foldlM_cons]
    refine Objects.Assign.bind_some_iff.mpr ⟨_,?_,ih⟩
    unfold execute
    exact Objects.Assign.bind_some_iff.mpr ⟨_,found,(Steps.result m head)⟩

theorem Runs.unique {us db s sorted a b} (ha : Runs m us db s sorted a)
    (hb : Runs m us db s sorted b) : a = b :=
  Option.some.inj ((Runs.result m ha).symm.trans (Runs.result m hb))

def complete (us : List Program) (entry : String) : Option World := do
  let g := projected m us
  let db := database g
  let .ready ← Modules.link db entry | none
  let start ← instantiate db g
  let sorted ← plan g entry
  run m us db (m.start start) sorted

def Evaluated (us : List Program) (entry : String) (last : World) : Prop :=
  ∃ start sorted,
    Modules.Links (database (projected m us)) entry .ready ∧
    instantiate (database (projected m us)) (projected m us) = some start ∧
    Orders (projected m us) [] [.visit entry] sorted ∧
    exactOrder (projected m us) sorted = true ∧
    Runs m us (database (projected m us)) (m.start start) sorted last

theorem complete_sound {us entry last} (ok : complete m us entry = some last) :
    Evaluated m us entry last := by
  unfold complete at ok
  dsimp only at ok
  cases linked : Modules.link (database (projected m us)) entry with
  | none => rw [linked] at ok; cases ok
  | some status =>
    rw [linked] at ok
    cases status with
    | invalid | missing | ambiguous => cases ok
    | ready =>
      change (instantiate (database (projected m us)) (projected m us) >>= _) = _ at ok
      obtain ⟨start,initialized,next⟩ := Objects.Assign.bind_some_iff.mp ok
      obtain ⟨sorted,built,ran⟩ := Objects.Assign.bind_some_iff.mp next
      exact ⟨start,sorted,Modules.link_sound linked,initialized,
        (plan_ok built).1,(plan_ok built).2,runs m ran⟩

theorem Evaluated.unique {us entry a b}
    (left : Evaluated m us entry a) (right : Evaluated m us entry b) : a = b := by
  obtain ⟨s,g,_,hs,hg,_,run⟩ := left
  obtain ⟨t,h,_,ht,hh,_,again⟩ := right
  cases Option.some.inj (hs.symm.trans ht)
  cases Orders.unique hg hh
  exact Runs.unique m run again

end JsProof.Test262.ModuleEffects
