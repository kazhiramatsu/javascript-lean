import Test262GeneratorMetaExceptions

/-!
The pinned property helper probes hidden own data properties. It
reads back the trial assignment, restores writable properties, and
performs the final configurable test by deletion without restoration.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorMeta
open Values Objects

def trialValue (v : V) : Option V := do
  match v with
  | .primitive (.number x) =>
    let n ← CallbackScripts.integer x
    guard (n ≥ 0)
    return num (if n = 0 then 1 else n.toNat - 1)
  | _ =>
    if v = str "unlikelyValue" then return str "unlikelyValue2"
    return str "unlikelyValue"

def writeCheck (h : Store) (i : ObjectId) (k : Key) (v : V) (w : Bool) : Option Store := do
  let trial ← trialValue v
  guard (!Properties.same v trial)
  let (.normal _,a) ← Objects.set poisonCall h i k trial (.object i) 1 | none
  let (.normal actual,b) ← Objects.get poisonCall a i k (.object i) 1 | none
  guard (Properties.same actual trial == w)
  if w then
    let (.normal true,t) ← Objects.set poisonCall b i k v (.object i) 1 | none
    return t
  return b

def deleteCheck (h : Store) (i : ObjectId) (k : Key) (c : Bool) : Option Store := do
  let (.normal _,t) ← Properties.delete h i k | none
  guard (((← t.node i).own k).isNone == c)
  return t

def Probe.agrees (old : V) (w c : Bool) : Probe → Bool
  | .descriptor v a e b =>
    decide (w = a ∧ e = false ∧ c = b) &&
      match v with
      | some x => Properties.same old (.primitive x)
      | none => true
  | .hidden => true
  | .readonly => !w
  | .configurable => c

def Probe.writes : Probe → Bool
  | .descriptor .. | .readonly => true
  | _ => false

def Probe.deletes : Probe → Bool
  | .descriptor .. | .configurable => true
  | _ => false

def Probe.run (h : World) (i : ObjectId) (k : Key) (q : Probe) :
    Option (Descriptor × World) := do
  guard (h.helpers == .property)
  if let .names := h.role i then none
  let o ← h.heap.node i
  let .data old w false c ← o.own k | none
  guard (q.agrees old w c)
  let ready ← if q.writes then writeCheck h.heap i k old w else some h.heap
  let final ← if q.deletes then deleteCheck ready i k c else some ready
  return (.data old w false c,{h with heap := final})

theorem hidden_own {h : Store} {i k o v w c}
    (node : h.node i = some o) (own : o.own k = some (.data v w false c)) :
    ¬ Properties.Enumerates h i k := by
  intro e
  cases e with
  | own present slot visible =>
    cases Option.some.inj (node.symm.trans present)
    rw [own] at slot
    cases slot
    cases visible
  | parent present absent _ _ =>
    cases Option.some.inj (node.symm.trans present)
    rw [own] at absent
    cases absent

theorem deleteChecked {h i k c t} (ok : deleteCheck h i k c = some t) :
    ∃ b o, Properties.delete h i k = some (.normal b,t) ∧
      t.node i = some o ∧ (o.own k).isNone = c := by
  rw [deleteCheck] at ok
  obtain ⟨⟨result,after⟩,del,ok⟩ := unpack ok
  cases result with
  | typeError | throwValue => cases ok
  | normal b =>
    obtain ⟨o,node,ok⟩ := unpack ok
    obtain ⟨_,gone,ok⟩ := unpack ok
    cases ok
    exact ⟨b,o,del,node,eq_of_beq (guarded gone)⟩
end JsProof.Test262.GeneratorMeta
