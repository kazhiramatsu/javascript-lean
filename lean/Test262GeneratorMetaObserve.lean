import Test262GeneratorMeta

/-!
Observable helper effects. The descriptor and the assignment are
checked independently. Every successful probe exhibits the old slot
and the precise sequence of ordinary operations that produced its
post-state, even for a non-configurable prototype property.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorMeta
open Values Objects

def TestedWrite (h : Store) (i : ObjectId) (k : Key) (old : V) (w : Bool) (out : Store) : Prop :=
  ∃ trial changed seen observed accepted,
    trialValue old = some trial ∧ old ≠ trial ∧
    Set poisonCall h i k trial (.object i) 1 (.normal accepted,changed) ∧
    Get poisonCall changed i k (.object i) 1 (.normal observed,seen) ∧
    Properties.same observed trial = w ∧
    (if w then Set poisonCall seen i k old (.object i) 1 (.normal true,out) else out = seen)

theorem testedWrite {h i k old w out} (ok : writeCheck h i k old w = some out) :
    TestedWrite h i k old w out := by
  rw [writeCheck] at ok
  obtain ⟨trial,chosen,ok⟩ := unpack ok
  obtain ⟨_,different,ok⟩ := unpack ok
  obtain ⟨⟨result,changed⟩,written,ok⟩ := unpack ok
  cases result with
  | typeError | throwValue => cases ok
  | normal accepted =>
    obtain ⟨⟨result,seen⟩,read,ok⟩ := unpack ok
    cases result with
    | typeError | throwValue => cases ok
    | normal actual =>
      obtain ⟨_,same,ok⟩ := unpack ok
      have distinct : old ≠ trial := by
        intro eq
        have falseValue := guarded different
        rw [(Properties.same_iff old trial).mpr eq] at falseValue
        cases falseValue
      refine ⟨trial,changed,seen,actual,accepted,chosen,distinct,
        set_iff.mpr written,get_iff.mpr read,eq_of_beq (guarded same),?_⟩
      cases w with
      | false => cases ok; rfl
      | true =>
        obtain ⟨⟨result,t⟩,restored,ok⟩ := unpack ok
        cases result with
        | typeError | throwValue => cases ok
        | normal b =>
          cases b <;> cases ok
          exact set_iff.mpr restored

def TestedDelete (h : Store) (i : ObjectId) (k : Key) (c : Bool) (out : Store) : Prop :=
  ∃ b o, Properties.delete h i k = some (.normal b,out) ∧
    out.node i = some o ∧ (o.own k).isNone = c

def Probed (h : World) (i : ObjectId) (k : Key) (q : Probe) (d : Descriptor) (t : World) :
    Prop :=
  h.helpers = .property ∧ ∃ o old w c ready final,
    h.heap.node i = some o ∧ o.own k = some d ∧ d = .data old w false c ∧
    Get poisonCall h.heap i k (.object i) 1 (.normal old,h.heap) ∧
    ¬ Properties.Enumerates h.heap i k ∧ q.agrees old w c = true ∧
    (if q.writes then TestedWrite h.heap i k old w ready else ready = h.heap) ∧
    (if q.deletes then TestedDelete ready i k c final else final = ready) ∧
    t = {h with heap := final}

theorem probed {h i k q d t} (ok : Probe.run h i k q = some (d,t)) :
    Probed h i k q d t := by
  rw [Probe.run] at ok
  obtain ⟨_,enabled,ok⟩ := unpack ok
  have helper : h.helpers = .property := eq_of_beq (guarded enabled)
  have cont : (do
      let o ← h.heap.node i
      let .data old w false c ← o.own k | none
      guard (q.agrees old w c)
      let ready ← if q.writes then writeCheck h.heap i k old w else some h.heap
      let final ← if q.deletes then deleteCheck ready i k c else some ready
      return (.data old w false c,{h with heap := final})) = some (d,t) := by
    cases shape : h.role i <;> rw [shape] at ok <;> first | exact ok | cases ok
  clear ok
  obtain ⟨o,node,cont⟩ := unpack cont
  obtain ⟨desc,own,cont⟩ := unpack cont
  cases desc with
  | accessor => cases cont
  | data old w e c =>
    cases e with
    | true => cases cont
    | false =>
      obtain ⟨_,agree,cont⟩ := unpack cont
      have core : ∀ ready final,
          (if q.writes then TestedWrite h.heap i k old w ready else ready = h.heap) →
          (if q.deletes then TestedDelete ready i k c final else final = ready) →
          Probed h i k q (.data old w false c) {h with heap := final} :=
        fun ready final wtest dtest =>
          ⟨helper,o,old,w,c,ready,final,node,own,rfl,⟨_,.own node own,.data⟩,
            hidden_own node own,guarded agree,wtest,dtest,rfl⟩
      cases q with
      | descriptor =>
        obtain ⟨ready,written,cont⟩ := unpack cont
        obtain ⟨final,deleted,cont⟩ := unpack cont
        cases cont
        exact core ready final (testedWrite written) (deleteChecked deleted)
      | readonly =>
        obtain ⟨ready,written,cont⟩ := unpack cont
        cases cont
        exact core ready ready (testedWrite written) rfl
      | configurable =>
        obtain ⟨ready,saved,cont⟩ := unpack cont
        cases saved
        obtain ⟨final,deleted,cont⟩ := unpack cont
        cases cont
        exact core h.heap final rfl (deleteChecked deleted)
      | hidden =>
        cases cont
        exact core h.heap h.heap rfl rfl

theorem verified {s v k q i d t}
    (ran : Step s (.verify v k q) ([.verified q i k d],t)) :
    ∃ r u, v.eval s "" = some (r,u) ∧ r.value = .object i ∧ Probed u i k q d t := by
  cases ran with
  | verify ok =>
    rw [World.verify] at ok
    obtain ⟨⟨⟨r,recv⟩,u⟩,eval,ok⟩ := unpack ok
    cases r with
    | primitive | symbol => cases ok
    | object =>
      obtain ⟨⟨d,t⟩,probedIt,ok⟩ := unpack ok
      cases ok
      exact ⟨_,u,eval,rfl,probed probedIt⟩
end JsProof.Test262.GeneratorMeta
