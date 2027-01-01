import FlowBindContracts

/-! Evaluate the metadata phases in a source program. The statements
cover every abrupt exit, including an exception outside the completion
alphabet of the ordinary object profiles. Each continuation starts in
the world left by the immediately preceding successful operation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow

/-- A normal result feeds the continuation. An abrupt result instead
determines the final world, with no assumption about later actions. -/
def Follows {A B : Type} (sys : Machine) (s : World) (first : Action A)
    (next : A → World → Exit B → World → Prop) (out : Exit B) (t : World) : Prop :=
  (∃ e, Runs sys first s (.error e) t ∧ out = .error e) ∨
    ∃ x u, Runs sys first s (.ok x) u ∧ next x u out t

theorem Runs.then_iff {A B : Type} {sys : Machine} {s t : World}
    {p : Action A} {k : A → Action B} {out : Exit B}
    {next : A → World → Exit B → World → Prop}
    (rest : ∀ x u a v, Runs sys (k x) u a v ↔ next x u a v) :
    Runs sys (Act.bind p k) s out t ↔ Follows sys s p next out t := by
  rw [Act.bind,Runs.bind_iff]
  constructor
  · rintro ⟨tag,u,head,tail⟩
    cases tag with
    | ok x => exact .inr ⟨x,u,head,(rest _ _ _ _).mp tail⟩
    | error e =>
      obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp tail
      exact .inl ⟨e,head,rfl⟩
  · rintro (⟨e,failed,rfl⟩ | ⟨x,u,got,done⟩)
    · exact ⟨_,_,failed,.done⟩
    · exact ⟨_,_,got,(rest _ _ _ _).mpr done⟩

namespace Binding
open Objects.BoundProperties (lengthKey nameKey)
open Objects.BoundMetadata (setInfo SetInfo set_iff shell lengthValue nameValue label)

variable {m : Module} {sys : Machine} {s t : World} {i j : Nat} {v r : Val}
  {args : List Val} {out : Exit Nat}

/-- The only step which publishes the internal slots. -/
def Publish (i j : Nat) (r : Val) (args : List Val) (v : Val) (s : World)
    (out : Exit Nat) (t : World) : Prop :=
  (label v).length ≤ 9007199254740991 ∧ ∃ h,
    SetInfo s.heap j nameKey (nameValue v) h ∧ out = .ok j ∧
    t = {s with heap := register j ⟨i,r,args,label v⟩ h}

def Measured (sys : Machine) (m : Module) (i j : Nat) (r : Val) (args : List Val)
    (v : Val) (s : World) (out : Exit Nat) (t : World) : Prop :=
  ∃ h, SetInfo s.heap j lengthKey (lengthValue args.length v) h ∧
    Follows sys {s with heap := h} (Act.readAt m i nameKey)
      (Publish i j r args) out t

def Stages (sys : Machine) (m : Module) (i : Nat) (r : Val) (args : List Val)
    (s : World) (out : Exit Nat) (t : World) : Prop :=
  ∃ o, s.heap.node i = some o ∧
    let (j,h) := s.heap.allocate (shell o)
    Follows sys {s with heap := h}
      (if (Module.callableAt m i).isSome || (o.own lengthKey).isSome
        then Act.readAt m i lengthKey else Act.pure .undef)
      (Measured sys m i j r args) out t

theorem publish_iff :
    Runs sys (finish (active m i r args) j v) s out t ↔ Publish i j r args v s out t := by
  rw [finish,Runs.read_iff]
  unfold Publish
  by_cases fits : (label v).length ≤ 9007199254740991
  · rw [ite_eq_left fits,and_iff_right fits]
    dsimp only [active]
    cases added : setInfo s.heap j nameKey (nameValue v) with
    | none =>
      constructor
      · intro bad; cases bad
      · rintro ⟨_,ok,_⟩
        rw [set_iff.mpr ok] at added
        cases added
    | some h =>
      rw [Runs.write_iff]
      constructor
      · intro ran
        obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp ran
        exact ⟨h,set_iff.mp added,rfl,rfl⟩
      · rintro ⟨u,ok,rfl,rfl⟩
        cases Option.some.inj (added.symm.trans (set_iff.mpr ok))
        exact .done
  · rw [ite_eq_right fits]
    exact ⟨fun bad => (by cases bad),fun bad => False.elim (fits bad.1)⟩

theorem measured_iff :
    Runs sys (length (active m i r args) j i args.length v) s out t ↔
      Measured sys m i j r args v s out t := by
  rw [length,Runs.read_iff]
  unfold Measured
  dsimp only [active]
  cases added : setInfo s.heap j lengthKey (lengthValue args.length v) with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨_,ok,_⟩
      rw [set_iff.mpr ok] at added
      cases added
  | some h =>
    rw [Runs.write_iff]
    have step := Runs.then_iff (p := Act.readAt m i nameKey)
      (k := finish (active m i r args) j)
      (s := {s with heap := h}) (t := t) (out := out) (sys := sys)
      (next := Publish i j r args) (fun _ _ _ _ => publish_iff)
    constructor
    · exact fun ran => ⟨h,set_iff.mp added,step.mp ran⟩
    · rintro ⟨u,ok,next⟩
      cases Option.some.inj (added.symm.trans (set_iff.mpr ok))
      exact step.mpr next

theorem stages_iff :
    Runs sys (create (active m i r args) i args.length) s out t ↔
      Stages sys m i r args s out t := by
  rw [create,Runs.read_iff]
  unfold Stages
  dsimp only [active]
  cases found : s.heap.node i with
  | none => exact ⟨fun bad => (by cases bad),by rintro ⟨_,bad,_⟩; cases bad⟩
  | some o =>
    rw [Runs.write_iff]
    have step := Runs.then_iff (p := readLength (active m i r args) i o)
      (k := length (active m i r args) s.heap.nodes.length i args.length)
      (s := {s with heap := (s.heap.allocate (shell o)).2}) (t := t) (out := out) (sys := sys)
      (next := Measured sys m i s.heap.nodes.length r args) (fun _ _ _ _ => measured_iff)
    constructor
    · exact fun ran => ⟨o,rfl,step.mp ran⟩
    · rintro ⟨u,eq,next⟩
      cases eq
      exact step.mpr next

theorem stored (ok : Stages sys m i r args s (.ok j) t) :
    j = s.heap.nodes.length ∧ ∃ name, boundAt t.heap j = some ⟨i,r,args,name⟩ := by
  obtain ⟨o,_,rest⟩ := ok
  rcases rest with ⟨_,_,impossible⟩ | ⟨_,_,_,_,_,next⟩
  · cases impossible
  rcases next with ⟨_,_,impossible⟩ | ⟨v,_,_,_,h,_,eq,rfl⟩
  · cases impossible
  cases eq
  exact ⟨rfl,label v,registered h _ _⟩

end Binding
end JsProof.Flow
