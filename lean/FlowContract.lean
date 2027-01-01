import FlowLaws
import FlowVisit

/-!
Contracts quantify over the incoming heap, the receiver and the full
argument list. A witness rules out an empty precondition. Every function
has a body obligation, including helpers with no callers. The policy is
checked at the dynamically resolved destination.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow

def validValue (h : Heap) : Val → Prop
  | .primitive v => v.WellFormed
  | .symbol _ => True
  | .object i => h.Valid (some i)

def validDescriptor (m : Module) (h : Heap) : Objects.Descriptor → Prop
  | .data v .. => validValue h v
  | .accessor g s .. =>
    (∀ i, g = some i → (Module.callableAt m i).isSome = true) ∧
    (∀ i, s = some i → (Module.callableAt m i).isSome = true)

/-- External inputs can extend a fresh realm by an ordinary finite graph.
Sharing and cycles in property values are allowed. Only prototype chains
must terminate. External records cannot have opaque function prototypes.
The registry has its own internal Error constructor hierarchy. -/
structure Extension (m : Module) (h : Heap) : Prop where
  registry : ∃ extras, h.nodes = (Module.initial m).heap.nodes ++ extras
  linked : h.Linked
  acyclic : h.Acyclic
  prototypes : ∀ extras, h.nodes = (Module.initial m).heap.nodes ++ extras →
    ∀ o ∈ extras, ∀ i, o.prototype = some i → Module.callableAt m i = none
  unique : ∀ o ∈ h.nodes, o.Unique
  properties : ∀ o ∈ h.nodes, ∀ k d, (k,d) ∈ o.properties → k.Valid ∧ validDescriptor m h d
  prototypeArray : Module.arrayProto m ∈ h.extra.arrays
  tagged : ∀ i ∈ h.extra.arrays, i ≠ 0 ∧ Module.callableAt m i = none ∧
    ∃ o n w, h.node i = some o ∧ o.own Objects.Assign.lengthKey = some (Objects.Arrays.lengthDesc n w) ∧
      n ≤ Objects.Arrays.maxLength ∧ Objects.Arrays.Fits o n
  /-- External inputs cannot inject executable code or dangling lexical slots. -/
  lexical : h.extra.closures = [] ∧ h.extra.cells = [] ∧ h.extra.bound = []
  closedPrivate : h.extra.privateSlots = []
  noProxies : h.extra.proxies = []
  noErrors : h.extra.errors = []

def admissible (m : Module) (h : Heap) (r : Val) (args : List Val) : Prop :=
  (h = (Module.initial m).heap ∨ Extension m h) ∧
  validValue h r ∧ ∀ x ∈ args, validValue h x

structure Contract where
  name : String
  pre : Heap → Val → List Val → Prop
  post : Heap → Val → List Val → Reply → Heap → Prop

abbrev Contracts := List Contract

def Contract.live (c : Contract) (m : Module) : Prop :=
  ∃ h r args, admissible m h r args ∧ c.pre h r args

def Contract.ensures (c : Contract) (s : World) (r : Val) (args : List Val) :
    Post World Reply :=
  fun out t => c.post s.heap r args out t.heap ∧ t.frames = s.frames ∧ t.receiver = s.receiver

theorem Contract.witness {c : Contract} {m : Module} {args : List Val}
    (valid : ∀ v ∈ args, validValue (Module.initial m).heap v)
    (ok : c.pre (Module.initial m).heap .undef args) : c.live m :=
  ⟨_,.undef,args,⟨.inl rfl,trivial,valid⟩,ok⟩

def contractAt (cs : Contracts) : Nat → Option Contract
  | 0 => none
  | i+1 => Module.entryAt cs i

def permit (m : Module) (cs : Contracts) : Permission
  | .iterate .., _ | .derived .., _ | .fields .., _ | .intercept .., _
  | .instanceCheck .., _ | .instanceStep .., _ => True
  | .enterNew id fresh _ args, s =>
    match Module.functionAt m id with
    | none => True
    | some fn =>
      ∃ c, contractAt cs id = some c ∧ c.name = fn.name ∧ c.pre s.heap (.object fresh) args
  | .invoke id receiver args, s =>
    match Module.functionAt m id with
    | none => True
    | some fn =>
      ∃ c, contractAt cs id = some c ∧ c.name = fn.name ∧ c.pre s.heap receiver args

def guarded (m : Module) (cs : Contracts) := system m (permit m cs)

def Body (m : Module) (cs : Contracts) (fn : Decl) (c : Contract) : Prop :=
  ∀ h r args, c.pre h r args →
    wp (guarded m cs) (Act.finishCall (execList m fn.body))
      (fun out t => c.post h r args out t.heap) ⟨h,[Env.params fn.params args],r⟩

structure Satisfies (m : Module) (cs : Contracts) (fn : Decl) (c : Contract) : Prop where
  named : c.name = fn.name
  live : c.live m
  body : Body m cs fn c

/-- Lockstep coverage rules out missing helpers, extra contracts and
contracts checked against a different declaration. -/
inductive Checks (m : Module) (cs : Contracts) : Module → Contracts → Prop where
  | nil : Checks m cs [] []
  | cons : Satisfies m cs fn c → Checks m cs more rest → Checks m cs (fn::more) (c::rest)

structure Verified (m : Module) (cs : Contracts) : Prop where
  nonempty : m ≠ []
  distinct : (m.map Decl.name).Nodup
  declarations : Checks m cs m cs

variable {m : Module} {cs : Contracts} {fn : Decl} {c : Contract}
  {s : World} {id : Nat} {r : Val} {args : List Val}

theorem Checks.names {fs ds} (h : Checks m cs fs ds) :
    ds.map Contract.name = fs.map Decl.name := by
  induction h with
  | nil => rfl
  | cons sat _ ih => rw [List.map_cons,List.map_cons,sat.named,ih]

theorem Checks.lookup {fs ds} (h : Checks m cs fs ds) {i : Nat}
    (hit : Module.entryAt fs i = some fn) :
    ∃ c, Module.entryAt ds i = some c ∧ Satisfies m cs fn c := by
  induction h generalizing i with
  | nil => cases hit
  | cons sat _ ih =>
    cases i with
    | zero => cases hit; exact ⟨_,rfl,sat⟩
    | succ i => exact ih hit

theorem Verified.lookup (h : Verified m cs) (hit : Module.functionAt m id = some fn) :
    ∃ c, contractAt cs id = some c ∧ Satisfies m cs fn c := by
  cases id with
  | zero => cases hit
  | succ i => exact h.declarations.lookup (i := i) hit

theorem Verified.coverage (h : Verified m cs) :
    cs.map Contract.name = m.map Decl.name ∧ (cs.map Contract.name).Nodup :=
  ⟨h.declarations.names, h.declarations.names.symm ▸ h.distinct⟩

theorem permit_iff (found : Module.functionAt m id = some fn)
    (listed : contractAt cs id = some c) (named : c.name = fn.name) :
    permit m cs (.invoke id r args) s ↔ c.pre s.heap r args := by
  rw [permit,found]
  constructor
  · rintro ⟨other,eq,_,pre⟩
    cases Option.some.inj (eq.symm.trans listed)
    exact pre
  · intro pre
    exact ⟨c,listed,named,pre⟩

theorem Satisfies.invoke (sat : Satisfies m cs fn c)
    (found : Module.functionAt m id = some fn) (listed : contractAt cs id = some c)
    (pre : c.pre s.heap r args) :
    wp (guarded m cs) (.send (.invoke id r args)) (c.ensures s r args) s := by
  apply wp.send_iff.mpr
  refine ⟨(permit_iff found listed sat.named).mpr pre,?_⟩
  change wp _ (expand m (.invoke id r args)) _ _
  rw [expand,found]
  apply wp.enter.mpr
  apply (sat.body s.heap r args pre).consequence
  intro out t post
  exact ⟨post,rfl,rfl⟩

theorem Verified.invocation (h : Verified m cs)
    (found : Module.functionAt m id = some fn) (listed : contractAt cs id = some c)
    (pre : c.pre s.heap r args) :
    wp (guarded m cs) (.send (.invoke id r args)) (c.ensures s r args) s := by
  obtain ⟨d,eq,sat⟩ := h.lookup found
  cases Option.some.inj (eq.symm.trans listed)
  exact sat.invoke found eq pre

theorem Verified.reached (h : Verified m cs)
    (found : Module.functionAt m id = some fn) (listed : contractAt cs id = some c)
    (pre : c.pre s.heap r args)
    {i : Nat} {d : Decl} {callee : Contract} {recv : Val} {xs : List Val} {t : World}
    (visit : Visits (expand m) (.send (.invoke id r args)) s (.invoke i recv xs) t)
    (target : Module.functionAt m i = some d) (recorded : contractAt cs i = some callee) :
    callee.pre t.heap recv xs := by
  obtain ⟨other,eq,sat⟩ := h.lookup target
  cases Option.some.inj (eq.symm.trans recorded)
  exact (permit_iff target eq sat.named).mp
    ((wp.policy_iff.mp (h.invocation found listed pre)).2 _ _ visit)

theorem permit_new_iff {fresh nt : Nat} (found : Module.functionAt m id = some fn)
    (listed : contractAt cs id = some c) (named : c.name = fn.name) :
    permit m cs (.enterNew id fresh nt args) s ↔ c.pre s.heap (.object fresh) args := by
  rw [permit,found]
  constructor
  · rintro ⟨other,eq,_,pre⟩
    cases Option.some.inj (eq.symm.trans listed)
    exact pre
  · intro pre
    exact ⟨c,listed,named,pre⟩

theorem Verified.reachedNew (h : Verified m cs)
    (found : Module.functionAt m id = some fn) (listed : contractAt cs id = some c)
    (pre : c.pre s.heap r args)
    {i fresh nt : Nat} {d : Decl} {callee : Contract} {xs : List Val} {t : World}
    (visit : Visits (expand m) (.send (.invoke id r args)) s (.enterNew i fresh nt xs) t)
    (target : Module.functionAt m i = some d) (recorded : contractAt cs i = some callee) :
    callee.pre t.heap (.object fresh) xs := by
  obtain ⟨other,eq,sat⟩ := h.lookup target
  cases Option.some.inj (eq.symm.trans recorded)
  exact (permit_new_iff (nt := nt) target eq sat.named).mp
    ((wp.policy_iff.mp (h.invocation found listed pre)).2 _ _ visit)

end JsProof.Flow
