import Test262IsArrayRealm

/-! Source-linked IsArray observations. A positive assertion requires
an actual array endpoint. A TypeError assertion requires a reachable
revoked proxy. Classification itself leaves the argument heap unchanged. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.IsArrayScripts
open Objects Values

theorem intrinsic : Constructors.Binds (Properties.standard "Array") ["Array","isArray"]
    ⟨["Array"],"isArray","isArray",1⟩ := by
  apply Constructors.lookup_iff.mp
  rfl

theorem arity_iff (s : State) (n : Nat) :
    step s (.arity n) = some s ↔ n = 1 := by
  have entry : signature = some ⟨["Array"],"isArray","isArray",1⟩ :=
    Constructors.lookup_iff.mpr intrinsic
  rw [step,entry]
  change (if n = 1 then some s else none) = some s ↔ _
  split
  · next yes => exact ⟨fun _ => yes,fun _ => rfl⟩
  · next no => exact ⟨fun bad => (by cases bad),fun yes => False.elim (no yes)⟩

theorem first_link (s : State) (i : ObjectId) (p : Proxies.Link) :
    link {s with links := (i,p) :: s.links} i = p := by
  rw [link]
  dsimp only
  rw [List.find?_cons]
  dsimp only
  rw [show (i == i) = true from Nat.beq_refl _]

theorem created (s : State) (t : ObjectId) (handler : Handler) :
    let r := createProxy s t handler
    ∃ g, link r.2 r.1 = .live t g ∧ r.2.realm.node r.1 = some {} ∧
      r.2.realm.extra.arrays = s.realm.extra.arrays := by
  cases handler with
  | empty => exact ⟨_,first_link _ _ _,Heap.node_allocate _ _,rfl⟩
  | throwing => exact ⟨_,first_link _ _ _,Heap.node_allocate _ _,rfl⟩

theorem revoked (s : State) (p : ObjectId) : link (revoke s p) p = .revoked :=
  first_link s p .revoked

theorem revoked_now {s : State} {p : ObjectId} {o : Object}
    (node : s.realm.node p = some o) (proxy : ArrayScripts.isArray s.realm p = false) :
    Arrays.Classifies (brands (revoke s p)) s.realm (.object p) .typeError :=
  .revoked node proxy (revoked s p)

theorem ordinary_child {s : State} {i : ObjectId} {o : Object}
    (node : s.realm.node i = some o) (ordinary : ArrayScripts.isArray s.realm i = false)
    (plain : link s i = .ordinary) :
    Arrays.Classifies (brands s) s.realm (.object i) (.normal false) :=
  .ordinary node ordinary plain

def Observed (s : State) (arg : Input) (expected : Objects.Completion Bool) (final : State) : Prop :=
  ∃ value, arg.eval s = some (value,final) ∧
    Arrays.isArray (brands final) final.realm value = some (expected,final.realm) ∧
    Arrays.Classifies (brands final) final.realm value expected

theorem test_iff (s : State) (arg : Input) (expected : Objects.Completion Bool) (final : State) :
    test s arg expected = some final ↔ Observed s arg expected final := by
  unfold test
  constructor
  · intro ok
    obtain ⟨⟨value,ready⟩,input,tail⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨answer,after⟩,checked,verdict⟩ := Assign.bind_some_iff.mp tail
    obtain ⟨relation,unchanged⟩ := Arrays.isArray_sound checked
    subst after
    dsimp only at verdict
    split at verdict
    · next same =>
      subst answer
      cases verdict
      exact ⟨value,input,checked,relation⟩
    · cases verdict
  · rintro ⟨value,input,checked,_⟩
    refine Assign.bind_some_iff.mpr ⟨_,input,Assign.bind_some_iff.mpr ⟨_,checked,?_⟩⟩
    exact ite_eq_left rfl

variable {s final : State} {arg : Input}

theorem Observed.array (ok : Observed s arg (.normal true) final) :
    ∃ i k o, arg.eval s = some (.object i,final) ∧
      Arrays.Targets (brands final) final.realm i k ∧ final.realm.node k = some o ∧
      ArrayScripts.isArray final.realm k = true := by
  obtain ⟨v,input,_,classified⟩ := ok
  cases v with
  | object i =>
    obtain ⟨_,_,path,node,array⟩ := Arrays.true_iff.mp classified
    exact ⟨_,_,_,input,path,node,array⟩
  | _ => cases classified

theorem Observed.revocation (ok : Observed s arg .typeError final) :
    ∃ i k o, arg.eval s = some (.object i,final) ∧
      Arrays.Targets (brands final) final.realm i k ∧ final.realm.node k = some o ∧
      link final k = .revoked := by
  obtain ⟨v,input,_,classified⟩ := ok
  cases v with
  | object i =>
    obtain ⟨_,_,path,node,_,revoked⟩ := Arrays.revoked_iff.mp classified
    exact ⟨_,_,_,input,path,node,revoked⟩
  | _ => cases classified

def Performs (before : State) (st : Statement) (after : State) : Prop :=
  match st with
  | .same x answer => Observed before x (.normal answer) after
  | .throws x => Observed before x .typeError after
  | st => step before st = some after

theorem step_iff (before : State) (st : Statement) (after : State) :
    step before st = some after ↔ Performs before st after := by
  cases st with
  | same | throws => exact test_iff _ _ _ _
  | _ => rfl

inductive Sequence : State → List Statement → State → Prop where
  | done : Sequence start [] start
  | next : Performs start x next → Sequence next rest after → Sequence start (x :: rest) after

theorem execute_iff (before : State) (ss : List Statement) (after : State) :
    execute before ss = some after ↔ Sequence before ss after := by
  induction ss generalizing before with
  | nil => exact ⟨fun eq => by cases eq; exact .done,fun steps => by cases steps; rfl⟩
  | cons x tail ih =>
    rw [execute,Assign.bind_some_iff]
    constructor
    · rintro ⟨next,first,rest⟩
      exact .next ((step_iff _ _ _).mp first) ((ih _).mp rest)
    · intro ran
      cases ran with
      | next first rest => exact ⟨_,(step_iff _ _ _).mpr first,(ih _).mpr rest⟩

theorem Sequence.deterministic {other : State} {ss : List Statement}
    (left : Sequence s ss final) (right : Sequence s ss other) : final = other :=
  Option.some.inj (((execute_iff _ _ _).mpr left).symm.trans ((execute_iff _ _ _).mpr right))

def Completes (ss : List Statement) : Prop :=
  (∃ m, Constructors.Binds (Properties.standard "Array") ["Array","isArray"] m) ∧
    ss.any observes = true ∧ ∃ after, Sequence initial ss after

theorem completes_iff (ss : List Statement) : check ss = true ↔ Completes ss := by
  simp only [check,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨_,ok⟩,done⟩
    cases result : execute initial ss with
    | none => rw [result] at done; cases done
    | some after => exact ⟨⟨_,intrinsic⟩,ok,_,(execute_iff _ _ _).mp result⟩
  · rintro ⟨⟨m,bound⟩,ok,after,steps⟩
    have table : signature = some m := Constructors.lookup_iff.mpr bound
    rw [(execute_iff _ _ _).mpr steps,table]
    exact ⟨⟨rfl,ok⟩,rfl⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts ss, LexedWith lexAll strict effective ts ∧ parse ts = some ss ∧ ss ≠ [] ∧ Completes ss

theorem pass {src header body : String} {ts : Source.Tokens}
    {ss : List Statement} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some ss)
    (nonempty : ss ≠ []) (ok : check ss = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨ts,ss,lexedWith lexAll bind comment tokens strict,parsed,nonempty,(completes_iff ss).mp ok⟩

end JsProof.Test262.IsArrayScripts
