import ObjectArrayJoinScan

/-! Expose values produced in order, including the committed prefix
before an abrupt getter or conversion. No reread can enter the trace. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArrayJoin
open Values

variable {S : Type}

inductive Picks (ops : Ops S) (i : ObjectId) :
    Heap S → Nat → List Text → Heap S → Prop where
  | done : Picks ops i h k [] h
  | more : ops.base.get h i (Assign.indexKey k) = some (.normal v,t) →
      element ops t v = some (.normal units,u) →
      Picks ops i u (k+1) rest w → Picks ops i h k (units :: rest) w

def render (separator : Text) (k : Nat) (a : Text) : List Text → Text
  | [] => a
  | units :: rest =>
    let front := if k = 0 then a else a ++ separator
    render separator (k+1) (front ++ units) rest

def Abrupt (out : Outcome S Text) : Prop :=
  match out.1 with
  | .normal _ => False
  | _ => True

variable {ops : Ops S} {p : Plan} {h t : Heap S} {i k work : Nat} {a b s : Text}
  {out : Outcome S Text}

theorem read_normal : read ops h i k = some (.normal s,t) ↔
    ∃ v u, ops.base.get h i (Assign.indexKey k) = some (.normal v,u) ∧
      element ops u v = some (.normal s,t) := by
  constructor
  · intro hit
    obtain ⟨⟨reply,u⟩,found,rest⟩ := Assign.bind_some_iff.mp hit
    cases reply with
    | typeError | throwValue => cases rest
    | normal v => exact ⟨v,u,found,rest⟩
  · rintro ⟨v,u,found,converted⟩
    rw [element_read found,converted]

theorem lead_eq (ok : lead p k a = some b) :
    b = if k = 0 then a else a ++ p.separator := by
  cases k with
  | zero => exact (Option.some.inj ok).symm
  | succ => exact (append_iff.mp ok).2

theorem Visits.parts (steps : Visits ops p h k a (.normal b,t) work) :
    ∃ units, Picks ops p.source h k units t ∧ units.length = work ∧
      b = render p.separator k a units := by
  generalize eq : (Completion.normal b,t) = out at steps
  induction steps with
  | done =>
    cases eq
    exact ⟨[],.done,rfl,rfl⟩
  | thrown | typeError => cases eq
  | more _ hit _ ih =>
    obtain ⟨rest,after,cost,joined⟩ := ih eq
    obtain ⟨front,units,left,found,last⟩ := advance_iff.mp hit
    obtain ⟨v,u,get,converted⟩ := read_normal.mp found
    refine ⟨units :: rest,.more get converted after,congrArg Nat.succ cost,?_⟩
    rw [render,← lead_eq left,joined,(append_iff.mp last).2]

theorem advance_abrupt (hit : advance ops p h k a = some out) (bad : Abrupt out) :
    read ops h p.source k = some out := by
  obtain ⟨front,_,rest⟩ := Assign.bind_some_iff.mp hit
  obtain ⟨⟨reply,next⟩,found,last⟩ := Assign.bind_some_iff.mp rest
  cases reply with
  | typeError | throwValue => cases last; exact found
  | normal =>
    obtain ⟨_,_,eq⟩ := Assign.bind_some_iff.mp last
    cases eq
    cases bad

theorem Visits.interrupted (steps : Visits ops p h k a out work) (bad : Abrupt out) :
    ∃ units current, Picks ops p.source h k units current ∧
      work = units.length + 1 ∧ k + units.length < p.length ∧
      read ops current p.source (k+units.length) = some out := by
  induction steps with
  | done => cases bad
  | typeError valid error | thrown valid error =>
    exact ⟨[],_,.done,rfl,valid,advance_abrupt error bad⟩
  | @more k h a u b out cost _ hit _ ih =>
    obtain ⟨rest,current,picked,work,before,error⟩ := ih bad
    obtain ⟨_,units,_,found,_⟩ := advance_iff.mp hit
    obtain ⟨_,_,get,converted⟩ := read_normal.mp found
    refine ⟨units :: rest,current,.more get converted picked,congrArg Nat.succ work,?_⟩
    rw [List.length_cons,← Nat.add_assoc,Nat.add_right_comm k rest.length 1]
    exact ⟨before,error⟩

theorem failure_source (hit : read ops h i k = some out) :
    (∃ v u, ops.base.get h i (Assign.indexKey k) = some (.normal v,u) ∧
      element ops u v = some out) ∨
    Abrupt out ∧ ops.base.get h i (Assign.indexKey k) =
      some (Outcome.map (fun _ => Value.undef) out) := by
  obtain ⟨⟨reply,u⟩,found,last⟩ := Assign.bind_some_iff.mp hit
  cases reply with
  | typeError | throwValue => cases last; exact .inr ⟨True.intro,found⟩
  | normal v =>
    exact .inl ⟨v,u,found,last⟩

end JsProof.Objects.ArrayJoin
