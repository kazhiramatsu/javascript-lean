import Test262TypedArrayOrdinary

/-! Replay every ordinary history against actual prepared typed-array
snapshots. Relabelling the local view leaves the view's backing bytes
alone. Detachment changes the capacity from the detach step onwards. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayOrdinary
open Objects TypedArrays
open TypedArrayIndex (Snapshot Classified fetch has inspect observed Access Sample Prepared)
open TypedArrayFamily (Features Factory Visits)
open Values (Text)

def project (a : Snapshot) (h : Store) : Snapshot :=
  let cap := if h.extra.detached then Capacity.detached else a.record.capacity
  {a with record := {a.record with id := 0, capacity := cap}}

theorem after_detach (a : Snapshot) (h : Store) :
    (project a (detach h)).record.capacity = .detached ∧
    (project a (detach h)).record.view = a.record.view ∧
    (project a (detach h)).bytes = a.bytes := ⟨rfl,rfl,rfl⟩

inductive ViewEffect (a : Snapshot) (h : Store) (key : Key) :
    Operation → Result → Prop where
  | get : fetch call (project a h) h key (.object 0) 4 = some out → ViewEffect a h key .get out
  | has : TypedArrayIndex.has (project a h) h key 4 = some yes →
      ViewEffect a h key .has (.normal (flag yes),h)
  | own {field : Access} : inspect (project a h) h key = some d →
      observed field d = some v → ViewEffect a h key (.own field) (.normal v,h)
  | put : Objects.Set call h 0 key (.primitive x) (.object 0) 4 out →
      ViewEffect a h key (.put x) (Outcome.map flag out)
  | define {d : Definition} : (prepare h d).2.node 0 = some o →
      Objects.Properties.Applied o key (prepare h d).1 t →
      ViewEffect a h key (.define d) (.normal .undef,(prepare h d).2.setNode 0 t)
  | erase : h.node 0 = some o → (o.own key).all Descriptor.configurable = true →
      ViewEffect a h key .erase (.normal (flag true),h.setNode 0 (o.erase key))

theorem Effect.view (effect : Effect h 0 key op out)
    (ordinary : Classified key .ordinary) (a : Snapshot) : ViewEffect a h key op out := by
  cases effect with
  | get done => exact .get ((typed_get ordinary (project a h)).mpr (.get done))
  | has done => exact .has ((typed_has ordinary (project a h) _).mpr (.has done))
  | own node seen => exact .own (typed_own ordinary (project a h) node) seen
  | put done => exact .put done
  | define node done => exact .define node done
  | erase node allowed => exact .erase node allowed

inductive Replay (a : Snapshot) (arg : Text) : Store → List Action → Store → Prop where
  | nil : Replay a arg h [] h
  | host : h.extra.detached = false → Replay a arg (detach h) rest u →
      Replay a arg h (.detach :: rest) u
  | parent : Classified (ref.get arg) .ordinary →
      Effect h 2 (ref.get arg) op (expected,t) → Replay a arg t rest u →
      Replay a arg h (.property true ref op expected :: rest) u
  | localView : Classified (ref.get arg) .ordinary →
      ViewEffect a h (ref.get arg) op (expected,t) → Replay a arg t rest u →
      Replay a arg h (.property false ref op expected :: rest) u

theorem Steps.replay (ok : Steps arg h actions t) (safe : ∀ op ∈ actions, legal arg op)
    (a : Snapshot) : Replay a arg h actions t := by
  induction ok with
  | nil => exact .nil
  | cons one _ ih =>
    have later := ih (fun op mem => safe op (.tail _ mem))
    have first := safe _ (.head _)
    cases one with
    | detach live => exact .host live later
    | @property parent ref op expected t effect =>
      cases parent with
      | true => exact .parent first.2 effect later
      | false => exact .localView first.2 (effect.view first.2 a) later

def atKey (p : Program) (arg : Text) : Prop :=
  match p.keys with
  | none => arg = []
  | some keys => arg ∈ keys

theorem at_key {p : Program} (ok : Execution h p.actions p.detach p.keys) (hit : atKey p arg) :
    Callback h p.actions p.detach arg := by
  rw [atKey] at hit
  generalize p.keys = keys at ok hit
  cases ok with
  | single done => cases hit;exact done
  | multiple _ visits _ => exact visits arg hit

def Record (p : Program) (h : Store) (little : Bool) (f : Factory) (k : Element) :=
  ∃ mem, Prepared p.sample k (p.effective f) little mem ∧
    ∀ arg, atKey p arg →
      ∃ t, Replay ⟨p.sample.record k (p.effective f),little,mem⟩ arg h p.actions t ∧
        t.extra.detached = p.detach ∧ t.node 1 = h.node 1 ∧ t.node 2 = h.node 2

theorem Verified.replay (ok : Verified p) :
    ∃ h, Steps [] start p.setup h ∧
      ∀ (flags : Features) (half little : Bool) (f : Factory), f ∈ p.options flags →
        Visits (Record p h little f) (p.sample.family.elements half) := by
  obtain ⟨h,setup,invoked⟩ := ok.invokes
  refine ⟨h,setup,?_⟩
  intro flags half little f selected
  apply TypedArrayFamily.visits_iff.mpr
  intro k member
  obtain ⟨mem,ready,exec⟩ :=
    TypedArrayFamily.visits_iff.mp (invoked.runs flags half little f selected) k member
  refine ⟨mem,ready,?_⟩
  intro arg hit
  obtain ⟨keys,t,steps,rest⟩ := at_key exec hit
  exact ⟨t,steps.replay keys _,rest⟩

theorem Pass.replay (source : Pass off strict effective) :
    ∃ a b ts p, LexedWith (TypedArrayResizeScan.lexCut a b) strict effective ts ∧
      parse ts = some p ∧ p.detach = off ∧ ∃ h, Steps [] start p.setup h ∧
      ∀ (flags : Features) (half little : Bool) (f : Factory), f ∈ p.options flags →
        Visits (Record p h little f) (p.sample.family.elements half) := by
  obtain ⟨a,b,ts,p,lexed,read,uses,verified⟩ := source
  exact ⟨a,b,ts,p,lexed,read,uses,verified.replay⟩

end JsProof.Test262.TypedArrayOrdinary
