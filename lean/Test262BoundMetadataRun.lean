import Test262BoundMetadataChain

/-! Execute each statement in order. Each helper call evaluates its
subject expression anew. This matters after the destructive test for
configurability. The helper operations are the ordinary descriptor
profile's actual write, enumeration and delete probes. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundMetadata
open Objects
open DescriptorScripts (Store)

def Command.request : Command → Option Request
  | .save _ r | .observe r .. | .failure r | .probe r .. | .verify r .. => some r
  | _ => none

def Command.observation : Command → Bool
  | .observe .. | .failure .. | .probe .. | .verify .. => true
  | _ => false

def inspect (helper : Bool) (c : Command) (out : ResultId) : Option Store := do
  let (tag,h) := out
  match c,tag with
  | .save x _,.normal i => put h true x (.object i)
  | .observe _ key expected,.normal i =>
    let (.normal v,t) ← get calls h i key.key (.object i) h.nodes.length | none
    guard (Test262.Properties.same v (.primitive expected))
    return t
  | .failure _,.throwValue (.object i) =>
    let error ← h.node i
    guard (decide (error.prototype = some errorPrototype))
    return h
  | .probe _ key op,.normal i =>
    guard helper
    DescriptorScripts.inspectProbe op h (.object i) key.asValue .undef none
  | .verify _ key fields,.normal i =>
    guard (helper && DescriptorScripts.expectation fields)
    let (expected,t) ← DescriptorScripts.checkValue h fields
    DescriptorScripts.verify t (.object i) key.asValue expected false
  | _,_ => none

theorem observed {h t : Store} {i : ObjectId} {key : Slot} {expected : Values.Datum}
    {helper : Bool} {r : Request}
    (ok : inspect helper (.observe r key expected) (.normal i,h) = some t) :
    ∃ v, Get calls h i key.key (.object i) h.nodes.length (.normal v,t) ∧
      Test262.Properties.same v (.primitive expected) = true := by
  obtain ⟨⟨tag,u⟩,read,rest⟩ := Assign.bind_some_iff.mp ok
  cases tag with
  | normal v =>
    obtain ⟨same,eq⟩ := DescriptorScripts.guard_then.mp rest
    cases eq
    exact ⟨v,Objects.get_iff.mpr read,same⟩
  | _ => cases rest

theorem thrown {out : ResultId} {t : Store} {helper : Bool} {r : Request}
    (ok : inspect helper (.failure r) out = some t) :
    ∃ i o, out = (.throwValue (.object i),t) ∧ t.node i = some o ∧
      o.prototype = some errorPrototype := by
  obtain ⟨tag,h⟩ := out
  cases tag with
  | throwValue v =>
    cases v with
    | object i =>
      obtain ⟨o,found,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨same,eq⟩ := DescriptorScripts.guard_then.mp rest
      cases eq
      exact ⟨i,o,rfl,found,of_decide_eq_true same⟩
    | _ => cases ok
  | _ => cases ok

def step (helper : Bool) (h : Store) (c : Command) :=
  match c.request with
  | none => before h c
  | some r => (issue h r).bind (inspect helper c)

def Step (helper : Bool) (h : Store) (c : Command) (t : Store) : Prop :=
  match c.request with
  | none => before h c = some t
  | some r => ∃ out, Issued h r out ∧ inspect helper c out = some t

theorem step_iff {h t : Store} {helper : Bool} {c : Command} :
    step helper h c = some t ↔ Step helper h c t := by
  unfold step Step
  cases c.request with
  | none => exact Iff.rfl
  | some =>
    refine Assign.bind_some_iff.trans ?_
    exact exists_congr fun _ => and_congr issue_iff Iff.rfl

def run (helper : Bool) : Store → List Command → Option Store
  | h,[] => some h
  | h,c::cs => do run helper (← step helper h c) cs

inductive Steps (helper : Bool) : Store → List Command → Store → Prop where
  | nil : Steps helper h [] h
  | more : Step helper h c t → Steps helper t cs u → Steps helper h (c::cs) u

theorem run_iff {helper : Bool} {h t : Store} {p : List Command} :
    run helper h p = some t ↔ Steps helper h p t := by
  induction p generalizing h with
  | nil =>
    constructor
    · intro ok;cases ok;exact .nil
    · intro ok;cases ok;rfl
  | cons c cs ih =>
    constructor
    · intro ok
      obtain ⟨u,first,rest⟩ := Assign.bind_some_iff.mp ok
      exact .more (step_iff.mp first) (ih.mp rest)
    · intro ok
      cases ok with
      | more first rest => exact Assign.bind_some_iff.mpr ⟨_,step_iff.mpr first,ih.mpr rest⟩

end JsProof.Test262.BoundMetadata
