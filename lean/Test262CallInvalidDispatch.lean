import Test262CallInvalidRead

/-!
Runtime call and construction share reference and argument evaluation. Numeric arguments are primitive numbers. The only successful constructors in the grammar are primitive wrappers with matching primitive inputs. The projection retains identity, prototype and indexed string descriptors, and excludes explicit reads of wrapper internal slots.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallInvalid
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object Outcome Completion)
open Objects.CallSequence (Argument Action dispatch single collect)
open RelationOrder (Store State)
open GeneratorMeta (unpack repack)

open Objects.CallSequence (construct Constructors Constructed Dispatched construct_iff dispatch_iff)
open Objects.Compound (chain Flow chain_iff)

def normal (v : V) : Action State V := fun h => some (.normal v,h)
def lookup (name : String) : Action State V := fun h => RelationOrder.reference h name

def boxed (id : ObjectId) : V → Bool
  | .primitive (.number _) => id == 3
  | .primitive (.text _) => id == 4
  | .primitive (.flag _) => id == 5
  | _ => false

def allocate (h : Store) (id : ObjectId) (actual : List V) (target : ObjectId) :
    Option (Outcome State ObjectId) := do
  guard (id == target)
  let [v] := actual | none
  guard (boxed id v)
  let o ← Objects.Assign.wrapper (fun _ => some (id+9)) v
  let (i,t) := h.allocate o
  pure (.normal i,t)

def ctors : Constructors State := ⟨fun _ i => decide (i ≤ 8),allocate⟩

def calls : Objects.Invocation.Operations State :=
  ⟨⟨9,fun _ => none,fun s _ _ => s⟩,fun _ _ _ _ => none,RelationOrder.callable,
    fun _ _ _ _ => none⟩

def asObject (out : Option (Outcome State ObjectId)) : Option (Outcome State V) :=
  out.map (Objects.Outcome.map Objects.Value.object)

def subject : Subject → Action State V
  | .literal d => normal (.primitive d)
  | .global => lookup "this"
  | .math => lookup "Math"
  | .varX => lookup "x"
  | .box name d => fun h => asObject (construct ctors h (lookup name) [single (normal (.primitive d))])
  | .badInitializer => fun h => asObject (construct ctors h (lookup "Math") [])

def args (e : Expression) : List (Argument State) :=
  e.actual.map fun n => single (normal (RelationOrder.num n))

def invoke (h : Store) (e : Expression) : Option (Outcome State V) :=
  if e.construct then asObject (construct ctors h (subject e.subject) (args e))
  else dispatch calls h (Objects.CallSequence.reference (subject e.subject) .undef) (args e)

def Invoked (h : Store) (e : Expression) (out : Outcome State V) :=
  if e.construct then
    ∃ answer, Constructed ctors h (subject e.subject) (args e) answer ∧
      out = Objects.Outcome.map Objects.Value.object answer
  else Dispatched calls h (Objects.CallSequence.reference (subject e.subject) .undef) (args e) out

theorem invoke_iff {h e out} : invoke h e = some out ↔ Invoked h e out := by
  rw [invoke,Invoked]
  split
  · constructor
    · intro ok
      unfold asObject at ok
      cases ans : construct ctors h (subject e.subject) (args e) with
      | some v => rw [ans] at ok; cases ok; exact ⟨v,construct_iff.mp ans,rfl⟩
      | none => rw [ans] at ok; cases ok
    · rintro ⟨v,done,rfl⟩
      rw [asObject,construct_iff.mpr done]; rfl
  · exact dispatch_iff

theorem failedInitializer (h : Store) : subject .badInitializer h = some (.typeError,h) := rfl

theorem wrapper {h t id vs target i}
    (ok : allocate h id vs target = some (.normal i,t)) :
    id = target ∧ h.node i = none ∧
    ∃ v o, vs = [v] ∧ boxed id v = true ∧
      Objects.Assign.wrapper (fun _ => some (id+9)) v = some o ∧ t.node i = some o := by
  obtain ⟨_,eq,ok⟩ := unpack ok
  cases vs with
  | nil => cases ok
  | cons v tail =>
    cases tail with
    | cons => cases ok
    | nil =>
      obtain ⟨_,checked,ok⟩ := unpack ok
      obtain ⟨o,created,ok⟩ := unpack ok
      cases ok
      exact ⟨Nat.eq_of_beq_eq_true (GeneratorMeta.guarded eq),h.allocate_fresh o,
        v,o,rfl,GeneratorMeta.guarded checked,created,h.node_allocate o⟩

def assignInitial (h : Store) : Option Subject → Option (Outcome State Unit)
  | none => some (.normal (),h)
  | some x => chain (subject x h) fun v t => some (.normal (),RelationOrder.bind t "x" v)

theorem initialized {x h t v} (ok : subject x h = some (.normal v,t)) :
    assignInitial h (some x) = some (.normal (),RelationOrder.bind t "x" v) := by
  rw [assignInitial,ok]; rfl

def trigger (h : Store) (a : Attempt) :=
  chain (assignInitial h a.init) fun _ t => invoke t a.expr

def Triggered (h : Store) (a : Attempt) (out : Outcome State V) :=
  Flow (assignInitial h a.init) (fun _ t result => Invoked t a.expr result) out

theorem trigger_iff {h a out} : trigger h a = some out ↔ Triggered h a out :=
  chain_iff fun _ _ _ => invoke_iff

theorem failed_before_write (h : Store) (e : Expression) (name : String) :
    trigger h ⟨some .badInitializer,e,name⟩ = some (.typeError,h) := rfl

theorem reference_error {h : Store} (absent : RelationOrder.lookup h "x" = none)
    (args : List Nat) (constructing : Bool) :
    invoke h ⟨constructing,.varX,args⟩ = some (RelationOrder.throwing h 17) := by
  have step : subject .varX h = some (RelationOrder.throwing h 17) := by
    exact RelationOrder.unbound (id:="x") rfl rfl absent
  cases constructing <;>
    simp only [invoke,Bool.false_eq_true,ite_false,ite_true,dispatch,construct,
      Objects.CallSequence.reference,step] <;> rfl

end JsProof.Test262.CallInvalid
