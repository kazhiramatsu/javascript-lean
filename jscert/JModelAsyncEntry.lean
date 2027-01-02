import JModelAsyncMachine
import Test262AsyncGenEnter

/-!
An assignment outside the call and a default-parameter initializer both
precede the prototype read. In the supplied-parameter case the store is
unchanged before that read. A fresh object is installed before the
observer inspects its parent.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.GeneratorEntry
open Flow Flow.Linear AsyncMachine
open Test262.AsyncGenEnter
open Test262.GeneratorMeta (Store V)

def setSlot : Source → Code Store Unit
  | .external x => AsyncMachine.modify (fun s => setPrototype s x)
  | .initializer rhs actual =>
    if actual = .undef then AsyncMachine.modify (fun s => setPrototype s rhs)
    else .done ()

theorem initialize_eq (src : Source) (s : Store) :
    Test262.AsyncGenEnter.enter s src = (effect (setSlot src) s).map
      (fun r => ⟨r.2,src.bound,src.events⟩) := by
  cases src with
  | external x =>
    rw [Test262.AsyncGenEnter.enter,setSlot,AsyncMachine.modify,effect,Linear.lookup]
    cases setPrototype s x <;> rfl
  | initializer rhs arg =>
    rw [Test262.AsyncGenEnter.enter,setSlot,Source.bound,Source.events]
    by_cases absent : arg = .undef
    · subst arg
      rw [ite_eq_left rfl,ite_eq_left rfl,ite_eq_left rfl,ite_eq_left rfl,AsyncMachine.modify,effect,Linear.lookup]
      cases setPrototype s rhs <;> rfl
    · rw [ite_eq_right absent,ite_eq_right absent,ite_eq_right absent,ite_eq_right absent]
      rfl

def step (g : Factory) (src : Source) : Code Store Observation :=
  (setSlot src).bind fun _ =>
  .read fun s => fetch (saved s) fun v =>
    let p := fromConstructor g.family g.source v
    (emit fun h : Store => h.allocate (instanceObject p)).bind fun i =>
    .read fun t => fetch (observed t i) fun parent =>
      .done ⟨src.bound,v,i,parent,initial g.family,src.events ++ [.get v,.create i p,.begin]⟩

theorem step_eq (g : Factory) (src : Source) (h : Store) :
    effect (step g src) h = invoke g h src := by
  rw [step,sequence,invoke,initialize_eq]
  cases effect (setSlot src) h with
  | none => rfl
  | some r =>
    obtain ⟨_,s⟩ := r
    dsimp only [Option.map,Option.bind_eq_bind]
    rw [Option.bind_some,Option.bind_some,effect,Linear.lookup]
    dsimp only [Option.bind_eq_bind]
    cases saved s with
    | none => rfl
    | some v =>
      rw [Option.bind_some,Option.bind_some,sequence,emit_effect]
      dsimp only [Option.bind_eq_bind]
      rw [Option.bind_some,effect,Linear.lookup]
      dsimp only [Option.bind_eq_bind]
      cases observed (s.allocate (instanceObject (fromConstructor g.family g.source v))).2
        (s.allocate (instanceObject (fromConstructor g.family g.source v))).1 <;> rfl

variable {g : Factory} {h t : Store} {src : Source} {x : Observation} {old : V}

theorem step_iff : Ends (step g src) h x t ↔ invoke g h src = some (x,t) := by
  rw [relation,runs_iff,step_eq]

theorem order (ready : Writable h old) (run : Ends (step g src) h x t) :
    x = expected g src (src.value old) h.nodes.length ∧
    Writable t (src.value old) ∧ Advanced h t x.parent := by
  obtain ⟨u,first,writable,advanced⟩ := invoke_exact ready g src
  cases Option.some.inj ((step_iff.mp run).symm.trans first)
  exact ⟨rfl,writable,advanced⟩

theorem supplied {arg rhs : V} (supplied : arg ≠ .undef) (ready : Writable h old)
    (run : Ends (step g (.initializer rhs arg)) h x t) :
    x.value = old ∧ x.parameter = some arg ∧
    x.log = [.instantiate,.initialize arg,.get old,.create x.id x.parent,.begin] := by
  rw [(order ready run).1]
  rw [Source.value,ite_eq_right supplied]
  exact ⟨rfl,by rw [expected,Source.bound,ite_eq_right supplied],
    by rw [expected,Source.events,ite_eq_right supplied]; rfl⟩

end JsProof.JSCert.Registered.GeneratorEntry
