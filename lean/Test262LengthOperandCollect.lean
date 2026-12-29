import Test262LengthOperandBuild

/-! DefineProperties needs an own key snapshot and an enumerable
descriptor conversion before the shared ArraySetLength step. Require
one collected entry whose key is length. DefineProperty converts the
descriptor argument directly. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.LengthOperand
open Objects
open Objects.Properties (Fields)
open KeyOperand (World State V hooks)

def gather (h : World) (src : ObjectId) : Bool → Option (Fields × World)
  | false => do
    let (.normal d,t) ← Objects.Properties.convert hooks src h.nodes.length h {}
      Objects.Properties.order | none
    return (d,t)
  | true => do
    let o ← h.node src
    let (.normal [(key,d)],t) ← Objects.Properties.collect hooks h.nodes.length h src o.ownKeys | none
    guard (decide (key = Assign.lengthKey))
    return (d,t)

inductive Gathered (h : World) (src : ObjectId) : Bool → Fields → World → Prop where
  | direct {d t} : Objects.Properties.Converts hooks src h.nodes.length h {}
      Objects.Properties.order (.normal d,t) → Gathered h src false d t
  | batch {o d t} : h.node src = some o →
      Objects.Properties.Collects hooks h.nodes.length src h o.ownKeys
        (.normal [(Assign.lengthKey,d)],t) → Gathered h src true d t

variable {h t : World} {src : ObjectId} {many : Bool} {d : Fields}

theorem gather_iff : gather h src many = some (d,t) ↔ Gathered h src many d t := by
  constructor
  · cases many with
    | false =>
      intro yes
      rw [gather] at yes
      obtain ⟨⟨r,u⟩,got,ok⟩ := Assign.bind_some_iff.mp yes
      cases r <;> cases ok
      exact .direct (Objects.Properties.convert_iff.mp got)
    | true =>
      intro yes
      rw [gather] at yes
      obtain ⟨o,hit,rest⟩ := Assign.bind_some_iff.mp yes
      obtain ⟨⟨r,u⟩,got,ok⟩ := Assign.bind_some_iff.mp rest
      cases r with
      | typeError | throwValue => cases ok
      | normal entries =>
        cases entries with
        | nil => cases ok
        | cons x rest =>
          obtain ⟨key,fields⟩ := x
          cases rest with
          | cons => cases ok
          | nil =>
            obtain ⟨name,eq⟩ := DescriptorScripts.guard_then.mp ok
            have keep : key = Assign.lengthKey := of_decide_eq_true name
            cases keep
            cases eq
            exact .batch hit (Objects.Properties.collect_iff.mp got)
  · intro ok
    cases ok with
    | direct read => rw [gather,Objects.Properties.convert_iff.mpr read];rfl
    | batch hit read =>
      rw [gather,hit]
      dsimp only [Bind.bind,Option.bind]
      rw [Objects.Properties.collect_iff.mpr read]
      rfl

def resize (h : World) (src : ObjectId) (many : Bool) : Option (Outcome State Bool) := do
  let (desc,t) ← gather h src many
  guard desc.value.isSome
  Arrays.SetLength.apply numbers rangeProto target desc t

def Resized (h : World) (src : ObjectId) (many : Bool) (out : Outcome State Bool) : Prop :=
  ∃ d v u, Gathered h src many d u ∧ d.value = some v ∧
    Arrays.SetLength.Applied numbers rangeProto target d u out

theorem resize_iff {out} : resize h src many = some out ↔ Resized h src many out := by
  unfold resize
  constructor
  · intro yes
    obtain ⟨⟨desc,u⟩,read,ok⟩ := Assign.bind_some_iff.mp yes
    obtain ⟨has,ok⟩ := DescriptorScripts.guard_then.mp ok
    cases val : desc.value with
    | none => rw [val] at has;cases has
    | some v =>
      exact ⟨desc,v,u,gather_iff.mp read,val,Arrays.SetLength.applied_iff.mp ok⟩
  · rintro ⟨desc,v,u,got,val,applied⟩
    rw [gather_iff.mpr got]
    apply DescriptorScripts.guard_then.mpr
    exact ⟨by rw [val];rfl,Arrays.SetLength.applied_iff.mpr applied⟩

theorem twice_if_object {i result u}
    (got : Gathered h src many d u) (obj : d.value = some (.object i))
    (ran : Resized h src many (.normal result,t)) :
    u.extra.calls.length + 2 ≤ t.extra.calls.length := by
  obtain ⟨f,_,s,other,_,done⟩ := ran
  cases Option.some.inj ((gather_iff.mpr got).symm.trans (gather_iff.mpr other))
  exact (twice obj done).1

theorem type_error {v u}
    (got : Gathered h src many d u) (val : d.value = some v) :
    resize h src many = some (.typeError,t) ↔
      Arrays.SetLength.Converted numbers v u (.typeError,t) ∨
      ∃ first s, Arrays.SetLength.Converted numbers v u (.normal first,s) ∧
        Arrays.SetLength.Converted numbers v s (.typeError,t) := by
  rw [resize_iff]
  constructor
  · rintro ⟨f,_,s,other,_,done⟩
    cases Option.some.inj ((gather_iff.mpr got).symm.trans (gather_iff.mpr other))
    rw [Arrays.SetLength.Applied,val] at done
    cases done with
    | typeError err => exact .inl err
    | normal ok thenNext =>
      cases thenNext with
      | typeError err => exact .inr ⟨_,_,ok,err⟩
      | normal _ commit => cases commit
  · intro bad
    refine ⟨d,v,u,got,val,?_⟩
    rw [Arrays.SetLength.Applied,val]
    obtain err | ⟨_,_,ok,err⟩ := bad
    · exact .typeError err
    · exact .normal ok (.typeError err)

end JsProof.Test262.LengthOperand
