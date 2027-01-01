import FlowPrivateStore

/-! Agreement on a successful profile computation includes every
supported abrupt completion and the corresponding post-store. An
unmodeled result in the small grammar gives no execution certificate. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Brand.Profile
open Test262
open Values (Datum)
open Objects (Object)

abbrev Compatible (sys : Machine) (s : World) (code : Action Val)
    (out : Option Classes.Computed) :=
  ∀ result, out = some result → Agrees sys s code Objects.Value.primitive result

/-- Invocation hypotheses are local to the selected method or accessor.
A getter has zero arguments, unlike a method given undefined. -/
def Invokes (sys : Machine) (s : World) (h : Classes.Store) (a : Classes.Address)
    (f : Classes.Apply) (id : Nat) (arg : Datum) (args : List Val) : Prop :=
  Compatible sys s (.send (.invoke id (.object a.receiver) args)) (f id a.receiver arg h)

def Reads (sys : Machine) (s : World) (h : Classes.Store) (a : Classes.Address)
    (f : Classes.Apply) : Prop :=
  match Classes.findSlot h a with
  | some (.getter id) | some (.accessor id _) => Invokes sys s h a f id .undef []
  | _ => True

def Writes (sys : Machine) (s : World) (h : Classes.Store) (a : Classes.Address)
    (f : Classes.Apply) (x : Datum) : Prop :=
  match Classes.findSlot h a with
  | some (.setter id) | some (.accessor _ id) => Invokes sys s h a f id x [.primitive x]
  | _ => True

variable {s : World} {h : Classes.Store} {a : Classes.Address} {f : Classes.Apply}
  {o : Object} {sys : Machine} {x : Datum} {r : Classes.Computed} {code : Action Val}

theorem Compatible.immediate (ran : Runs sys code s (reply Objects.Value.primitive r.1) s)
    (same : Related s r.2) : Compatible sys s code (some r) := by
  rintro _ eq
  cases eq
  exact ⟨s,ran,same⟩

theorem read (same : Related s h) (live : h.node a.receiver = some o)
    (callbacks : Reads sys s h a f) :
    Compatible sys s (readAt (address a)) (Classes.privateRead f h a) := by
  have link := same.find a
  have valid : s.heap.node (address a).receiver = some o := same.live live
  rw [Classes.privateRead]
  rw [Reads] at callbacks
  cases seen : Classes.findSlot h a with
  | none =>
    rw [seen] at link
    exact Compatible.immediate (missing_read valid link) same
  | some v =>
    rw [seen] at link callbacks
    cases v with
    | field x => exact Compatible.immediate (read_field valid link) same
    | method id => intro _ eq; cases eq
    | setter id =>
      apply Compatible.immediate _ same
      rw [readAt,inspect_iff valid,link]
      exact .done
    | getter id =>
      intro r matched
      obtain ⟨t,ran,post⟩ := callbacks r matched
      exact ⟨_,(getter_iff (g := id) (other := none) valid link).mpr ran,post⟩
    | accessor id j =>
      intro r matched
      obtain ⟨t,ran,post⟩ := callbacks r matched
      exact ⟨_,(getter_iff (g := id) (other := some j) valid link).mpr ran,post⟩

theorem setter (same : Invokes sys s h a f i x [.primitive x])
    (live : s.heap.node (address a).receiver = some o)
    (found : Brand.find s.heap (address a) = some (.accessor g (some i))) :
    Compatible sys s (writeAt (address a) (.primitive x))
      (do let out ← f i a.receiver x h; return out.map (fun _ => x)) := by
  intro result eq
  cases call : f i a.receiver x h with
  | none => rw [call] at eq; cases eq
  | some out =>
    rw [call] at eq
    cases eq
    obtain ⟨t,ran,post⟩ := same out call
    refine ⟨_,(setter_iff live found).mpr ⟨_,ran,?_⟩,post⟩
    obtain ⟨r,w⟩ := out
    cases r <;> rfl

theorem write (same : Related s h) (live : h.node a.receiver = some o)
    (callbacks : Writes sys s h a f x) :
    Compatible sys s (writeAt (address a) (.primitive x)) (Classes.privateWrite f h a x) := by
  have link := same.find a
  have valid : s.heap.node (address a).receiver = some o := same.live live
  rw [Classes.privateWrite]
  rw [Writes] at callbacks
  cases seen : Classes.findSlot h a with
  | none =>
    rw [seen] at link
    exact Compatible.immediate (missing_write valid link) same
  | some v =>
    rw [seen] at link callbacks
    cases v with
    | field y =>
      rintro _ eq
      cases eq
      exact ⟨_,write_field (x := .primitive y) valid link (.primitive x),same.put a (.field x)⟩
    | method id => exact Compatible.immediate (method_readonly (f := id) valid link _) same
    | getter id =>
      apply Compatible.immediate _ same
      rw [writeAt,inspect_iff valid,link]
      exact .done
    | setter id => exact setter (i := id) (g := none) callbacks valid link
    | accessor j id => exact setter (i := id) (g := some j) callbacks valid link

end JsProof.Flow.Brand.Profile
