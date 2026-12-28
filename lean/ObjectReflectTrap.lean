import ObjectReflectRules

/-! The throwing branch shared by proxy internal methods, ECMA-262
(2025) §10.5. The proxy has an ordinary handler and target. Neither
the lookup nor the trap call is elided. A trap's normal completion
would require method-specific invariant checks. This branch stops
without a verdict in that case and on absent traps. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Reflection.Trap
open Properties (Fields Field)
variable {S : Type}

def keyValue : Key → Value
  | .string s => .primitive (.text s)
  | .symbol i => .symbol i

def event (m : Method) := Key.string ((bytes m.spelling).map Char.toNat)

def part (k : Field) : Option Value → List (Key × Descriptor)
  | none => []
  | some v => [(k.key,.fresh v)]

def flag (b : Bool) := Value.primitive (.flag b)
def accessor (f : Option ObjectId) := (f.map Value.object).getD .undef

-- §6.2.6.4. Missing fields stay absent. An explicitly undefined
-- getter or setter still creates a property in the descriptor object.
def descriptor (root : ObjectId) (d : Fields) : Object :=
  { prototype := some root
    properties := part .value d.value ++ part .writable (d.writable.map flag) ++
      part .getter (d.getter.map accessor) ++ part .setter (d.setter.map accessor) ++
      part .enumerable (d.enumerable.map flag) ++ part .configurable (d.configurable.map flag) }

def arguments (root target : ObjectId) (h : Heap S) (a : Action) : List Value × Heap S :=
  match a with
  | .define k d =>
    let (i,t) := h.allocate (descriptor root d)
    ([.object target,keyValue k,.object i],t)
  | .erase k | .own k | .has k => ([.object target,keyValue k],h)
  | .read k r => ([.object target,keyValue k,r],h)
  | .write k v r => ([.object target,keyValue k,v,r],h)
  | .prototype | .prevent | .extensible => ([.object target],h)

theorem received_fields (root target : ObjectId) (h : Heap S) (k : Key) (d : Fields) :
    ∃ i t, arguments root target h (.define k d) = ([.object target,keyValue k,.object i],t) ∧
      h.node i = none ∧ t.node i = some (descriptor root d) :=
  ⟨_,_,rfl,h.allocate_fresh (descriptor root d),h.node_allocate (descriptor root d)⟩

abbrev Invoke (S : Type) :=
  Heap S → ObjectId → Value → List Value → Option (Outcome S Value)

def invoke (root : ObjectId) (call : Invoke S) (target handler : ObjectId)
    (a : Action) (f : Value) (h : Heap S) : Option (Outcome S Value) := do
  let .object id := f | none
  let (xs,t) := arguments root target h a
  Outcome.after (call t id (.object handler) xs) (fun _ _ => none)

def run (root : ObjectId) (getters : Calls S) (call : Invoke S) (h : Heap S)
    (target handler : ObjectId) (a : Action) : Option (Outcome S Value) :=
  Outcome.after (get getters h handler (event a.method) (.object handler) h.nodes.length)
    (invoke root call target handler a)

def Called (root : ObjectId) (call : Invoke S) (target handler : ObjectId)
    (a : Action) (v : Value) (h : Heap S) (out : Outcome S Value) : Prop :=
  ∃ id, v = .object id ∧
    let (xs,t) := arguments root target h a
    Outcome.Then (call t id (.object handler) xs) (fun _ _ _ => False) out

def Trapped (root : ObjectId) (getters : Calls S) (call : Invoke S) (h : Heap S)
    (target handler : ObjectId) (a : Action) (out : Outcome S Value) : Prop :=
  Outcome.Follows (Get getters h handler (event a.method) (.object handler) h.nodes.length)
    (Called root call target handler a) out

variable {root target handler : ObjectId} {a : Action} {call : Invoke S} {getters : Calls S}
  {h : Heap S} {v : Value} {out : Outcome S Value}

theorem invoke_iff :
    invoke root call target handler a v h = some out ↔ Called root call target handler a v h out := by
  cases v with
  | object f =>
    unfold Called invoke
    constructor
    · intro ok
      refine ⟨f,rfl,?_⟩
      exact (Outcome.then_iff (next := fun _ _ _ => False)
        (run := fun _ _ => none) (fun _ _ => ⟨fun no => (by cases no),False.elim⟩)).mp ok
    · rintro ⟨id,eq,ok⟩
      cases eq
      exact (Outcome.then_iff (fun _ _ => ⟨fun no => (by cases no),False.elim⟩)).mpr ok
  | _ =>
    constructor
    · intro no; cases no
    · rintro ⟨_,no,_⟩; cases no

theorem run_iff : run root getters call h target handler a = some out ↔
    Trapped root getters call h target handler a out :=
  Outcome.after_iff (fun _ => Objects.get_iff.symm) (fun _ _ => invoke_iff)

theorem no_normal {t : Heap S} (done :
    Trapped root getters call h target handler a (.normal v,t)) : False := by
  cases done with
  | normal _ later =>
    obtain ⟨_,_,effect⟩ := later
    cases effect with
    | normal _ impossible => exact impossible

end JsProof.Objects.Reflection.Trap
