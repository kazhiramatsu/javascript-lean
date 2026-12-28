import ObjectBoundMetadata

/-! The executable binding operation and the ordered metadata relation
agree on every admitted result. Exceptions retain the state of the getter. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.BoundMetadata
open BoundProperties (lengthKey nameKey)
variable {S : Type} {call : Calls S} {target captured id : Nat}
  {h s t : Heap S} {out : Outcome S ObjectId} {value error : Value} {o : Object}

theorem named_iff : finish id value h = some out ↔ Named id value h out := by
  unfold finish Named
  by_cases fits : (label value).length ≤ 9007199254740991
  · rw [ite_eq_left fits]
    refine Assign.bind_some_iff.trans ?_
    constructor
    · rintro ⟨u,hit,eq⟩
      exact ⟨fits,u,set_iff.mp hit,(Option.some.inj eq).symm⟩
    · rintro ⟨_,u,hit,rfl⟩
      exact ⟨u,set_iff.mpr hit,rfl⟩
  · rw [ite_eq_right fits]
    exact ⟨fun bad => (by cases bad),fun bad => False.elim (fits bad.1)⟩

theorem bind_iff : bind call target captured h = some out ↔ Bound call target captured h out := by
  unfold bind Bound
  refine Assign.bind_some_iff.trans ?_
  refine exists_congr fun obj => and_congr_right fun _ => ?_
  apply Outcome.after_iff (fun _ => length_iff)
  intro x a
  refine Assign.bind_some_iff.trans ?_
  refine exists_congr fun b => and_congr set_iff ?_
  exact Outcome.after_iff (fun _ => Objects.get_iff.symm) (fun _ _ => named_iff)

theorem deterministic {other : Outcome S ObjectId} (left : Bound call target captured h out)
    (right : Bound call target captured h other) : out = other :=
  Option.some.inj ((bind_iff.mpr left).symm.trans (bind_iff.mpr right))

theorem absent (missing : o.own lengthKey = none) :
    readLength call target o h = some (.normal .undef,h) := by rw [readLength,missing]

theorem failed_length (found : h.node target = some o)
    (raised : LengthRead call target o (h.allocate (shell o)).2 (.throwValue error,t)) :
    bind call target captured h = some (.throwValue error,t) :=
  bind_iff.mpr ⟨o,found,.thrown raised⟩

theorem failed_name (found : h.node target = some o)
    (len : LengthRead call target o (h.allocate (shell o)).2 (.normal value,s))
    (placed : SetInfo s h.nodes.length lengthKey (lengthValue captured value) u)
    (raised : Get call u target nameKey (.object target) u.nodes.length (.throwValue error,t)) :
    bind call target captured h = some (.throwValue error,t) :=
  bind_iff.mpr ⟨o,found,.normal len ⟨u,placed,.thrown raised⟩⟩

theorem normal {i : ObjectId} (done : Bound call target captured h (.normal i,t)) :
    i = h.nodes.length ∧ ∃ o x a b y c,
      h.node target = some o ∧
      LengthRead call target o (h.allocate (shell o)).2 (.normal x,a) ∧
      SetInfo a i lengthKey (lengthValue captured x) b ∧
      Get call b target nameKey (.object target) b.nodes.length (.normal y,c) ∧
      SetInfo c i nameKey (nameValue y) t := by
  obtain ⟨o,found,steps⟩ := done
  cases steps with
  | normal len more =>
    obtain ⟨b,placed,reads⟩ := more
    cases reads with
    | normal read finish =>
      obtain ⟨_,_,named,eq⟩ := finish
      cases eq
      exact ⟨rfl,o,_,_,b,_,_,found,len,placed,read,named⟩

end JsProof.Objects.BoundMetadata
