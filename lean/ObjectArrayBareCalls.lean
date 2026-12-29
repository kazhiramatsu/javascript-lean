import ObjectArrayBareBindings

/-!
Bare Script calls look up a data binding. A global environment
record's WithBaseObject is undefined even though top-level this
denotes the global object. Only already-evaluated argument values
are accepted, so reading a value does not execute any of its hooks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.ArrayBare
open TopLevel (Env globalWrite varProperty)
open CallSequence (Argument Collected Target Action)

structure Site where
  name : Key
  id : ObjectId
  method : Method
  args : List Value
  deriving Lean.ToExpr, Repr

variable {S : Type}

def operand (v : Value) : Argument S :=
  CallSequence.single (fun h => some (.normal v,h))

theorem values (h : Heap S) (pre args : List Value) :
    Collected h pre (args.map operand) (.normal (pre ++ args),h) := by
  induction args generalizing pre with
  | nil => rw [List.append_nil];exact .done
  | cons v vs ih =>
    have next := ih (pre ++ [v])
    rw [List.append_assoc,List.singleton_append] at next
    exact .next (vs:=[v]) (t:=h) rfl next

def load (e : Env) (mode : Bool) (k : Key) : Action S Value :=
  fun h => (e.read (.script mode) k).map (fun v => (.normal v,h))

def Called (e : Env) (mode : Bool) (s : Site) :=
  ∀ (S : Type) (h : Heap S) (budget : Nat), ∃ r : Value,
    CallSequence.reference (load e mode s.name) .undef h =
      some (.normal (⟨.object s.id,r⟩ : Target),h) ∧
    r = .undef ∧ Collected h [] (s.args.map operand) (.normal s.args,h) ∧
    Stops h r s.args budget s.method

theorem called {e : Env} {mode : Bool} {s : Site}
    (read : e.read (.script mode) s.name = some (.object s.id)) : Called e mode s := by
  intro S h budget
  refine ⟨.undef,?_,rfl,values h [] s.args,stops ..⟩
  rw [CallSequence.reference,load,read]
  rfl

def Keeps (e : Env) (keys : List Key) := ∀ k ∈ keys, Watched e.target k

inductive Sequence (mode : Bool) (keys : List Key) : Env → List Site → Env → Prop where
  | done : Keeps e keys → Sequence mode keys e [] e
  | next {s : Site} : e.assign (.script mode) s.name (.object s.id) = some u →
      Called u mode s → Keeps u keys → Sequence mode keys u ss t →
      Sequence mode keys e (s::ss) t

theorem run (mode : Bool) {keys : List Key} {e : Env} {ss : List Site}
    (localFree : e.locals = []) (kept : Keeps e keys)
    (clear : ∀ s ∈ ss, s.name ∉ keys)
    (ready : ∀ s ∈ ss, Reserved e.target s.name) :
    ∃ t, Sequence mode keys e ss t := by
  induction ss generalizing e with
  | nil => exact ⟨_,.done kept⟩
  | cons s ss ih =>
    let u := globalWrite e s.name (.object s.id)
    have free : TopLevel.find s.name e.locals = none := by rw [localFree];rfl
    have visible : Called u mode s := called (TopLevel.read_script free mode _)
    have next : Keeps u keys := by
      intro k kGuard
      obtain ⟨f,p⟩ := kept _ kGuard
      have ne : k ≠ s.name := fun eq => clear s (.head _) (eq ▸ kGuard)
      exact ⟨f,(Object.own_put_other _ ne _).trans p⟩
    have vars : ∀ q ∈ ss, Reserved u.target q.name := by
      intro q member
      by_cases same : q.name = s.name
      · rw [same];exact ⟨_,Object.own_put ..⟩
      · obtain ⟨v,p⟩ := ready _ (.tail _ member)
        exact ⟨v,(Object.own_put_other _ same _).trans p⟩
    obtain ⟨final,exec⟩ := ih (e:=u) localFree next (fun q h => clear q (.tail _ h)) vars
    obtain ⟨old,bound⟩ := ready s (.head _)
    have set : e.assign (.script mode) s.name (.object s.id) = some u := by
      simp only [TopLevel.Env.assign,free,bound,varProperty];rfl
    exact ⟨_,.next set visible next exec⟩

def Complete (mode : Bool) (keys : List Key) (sites : List Site) :=
  ∀ initial : Env, Open initial → (∀ k ∈ keys, initial.target.own k = none) →
    ∃ declared watched finalEnv,
      Hoisted mode initial (sites.map Site.name) declared ∧
      Installed declared.target 50 keys watched ∧
      Sequence mode keys {declared with target := watched} sites finalEnv

theorem site_mem {s : Site} {ss : List Site} (m : s ∈ ss) :
    s.name ∈ ss.map Site.name := by
  induction m with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem came_from {k : Key} {ss : List Site} (h : k ∈ ss.map Site.name) :
    ∃ s ∈ ss, s.name = k := by
  induction ss with
  | nil => cases h
  | cons b bs ih =>
    cases h with
    | head => exact ⟨_,.head _,rfl⟩
    | tail _ rest =>
      obtain ⟨s,p,q⟩ := ih rest
      exact ⟨s,.tail _ p,q⟩

theorem complete (mode : Bool) {keys : List Key} {sites : List Site}
    (unique : keys.Nodup) (clear : ∀ s ∈ sites, s.name ∉ keys) : Complete mode keys sites := by
  intro initial openEnv empty
  obtain ⟨env,init,ready,known,frame⟩ := declare mode openEnv (sites.map Site.name)
  have absent : ∀ k ∈ keys, env.target.own k = none := by
    intro k mem
    apply Eq.trans (frame k _)
    · exact empty _ mem
    · intro inMap
      obtain ⟨s,h,rfl⟩ := came_from inMap
      exact clear s h mem
  obtain ⟨o,installed,watched,held⟩ := install 50 ready.grows absent unique
  have slots : ∀ s ∈ sites, Reserved o s.name := by
    intro s h
    exact ⟨.undef,(held _ (clear s h)).trans (known _ (site_mem h))⟩
  obtain ⟨t,steps⟩ := run mode (e:={env with target := o}) ready.locals watched clear slots
  exact ⟨env,o,t,init,installed,steps⟩

end JsProof.Objects.ArrayBare
