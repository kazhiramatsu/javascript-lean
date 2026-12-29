import Test262EnumerateArgumentsKeys

/-! The branch with `in` short circuits from left to right. The returned
arguments variant first visits own enumerable names using for-in and
push, then independently obtains Object.keys and iterates that result. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.EnumerateArguments
open Objects Values DescriptorScripts
open Objects.Enumerate (appendOwn)
open ArgumentScripts (Frame Entered)

inductive Body where
  | membership (length : Nat) (indices : List Nat)
  | compareLog
  deriving Repr, Lean.ToExpr

structure Item where
  params : List String
  args : List DescriptorScripts.Scalar
  body : Body
  deriving Repr, Lean.ToExpr

def Item.call (x : Item) : ArgumentScripts.Program := ⟨x.params,x.args,[]⟩

abbrev Program := List Item

def matchesLength (m : Frame) (n : Nat) (ns : List Nat) : Option Unit := do
  let (j,t) ← keys m.heap m.id
  let (.normal (.primitive (.number size)),s) ← atKey t j Assign.lengthKey | none
  guard (size.strictEqual (.ofNat n))
  guard (members m.id j s ns)

def Returned (m : Frame) (n : Nat) (ns : List Nat) : Prop :=
  ∃ j t size s, Keys m.heap m.id j t ∧
    atKey t j Assign.lengthKey = some (.normal (.primitive (.number size)),s) ∧
    size.strictEqual (.ofNat n) = true ∧ Members m.id j s ns

theorem returned {m n ns} (ok : matchesLength m n ns = some ()) : Returned m n ns := by
  unfold matchesLength at ok
  obtain ⟨⟨j,t⟩,done,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨result,s⟩,seen,more⟩ := Assign.bind_some_iff.mp rest
  cases result with
  | normal v =>
    cases v with
    | primitive d =>
      cases d with
      | number size =>
        obtain ⟨yes,passed⟩ := guard_then.mp more
        refine ⟨j,t,size,s,enumerated done,seen,yes,all_members ?_⟩
        cases eq : members m.id j s ns
        · change guard (members m.id j s ns) = some () at passed
          rw [eq] at passed
          cases passed
        rfl
      | _ => cases more
    | _ => cases more
  | _ => cases more

def logged (m : Frame) : Option Unit := do
  let (a,t) ← Objects.Enumerate.create factory m.heap []
  let (_,u) ← ForIn.run (appendOwn m.id a) 256 t (ForIn.start m.id)
  let (b,s) ← keys u m.id
  let _ ← ForIn.run (compared a b) 256 s (ForIn.start b)
  return ()

def Compared (m : Frame) : Prop :=
  ∃ a t ks u b s js v,
    Objects.Enumerate.Created factory m.heap [] a t ∧
    ForIn.Walk (appendOwn m.id a) t (ForIn.start m.id) ks u ∧
    Keys u m.id b s ∧ ForIn.Walk (compared a b) s (ForIn.start b) js v ∧
    ks.Nodup ∧ js.Nodup ∧ ∀ i, i ≠ a → u.node i = t.node i

theorem compared_log {m} (ok : logged m = some ()) : Compared m := by
  unfold logged at ok
  obtain ⟨⟨a,t⟩,new,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨ks,u⟩,pushes,more⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨b,s⟩,list,last⟩ := Assign.bind_some_iff.mp more
  obtain ⟨⟨js,v⟩,tests,_⟩ := Assign.bind_some_iff.mp last
  have first := ForIn.sound pushes
  have second := ForIn.sound tests
  exact ⟨a,t,ks,u,b,s,js,v,Objects.Enumerate.created new,first,enumerated list,
    second,first.once,second.once,fun _ => Objects.Enumerate.append_keeps first⟩

def perform (m : Frame) : Body → Option Unit
  | .membership n ns => matchesLength m n ns
  | .compareLog => logged m

def execute (strict : Bool) (x : Item) : Option Unit := do
  let m ← ArgumentScripts.enter strict x.call
  perform m x.body

def Complete (m : Frame) : Body → Prop
  | .membership n ns => Returned m n ns
  | .compareLog => Compared m

def Observed (strict : Bool) (x : Item) : Prop :=
  ∃ m, Entered strict x.call m ∧ Complete m x.body

theorem observed {strict x} (ok : (execute strict x).isSome = true) : Observed strict x := by
  cases eq : execute strict x with
  | none => rw [eq] at ok; cases ok
  | some value =>
    cases value
    unfold execute at eq
    obtain ⟨m,started,done⟩ := Assign.bind_some_iff.mp eq
    refine ⟨m,ArgumentScripts.enter_iff.mp started,?_⟩
    cases body : x.body with
    | membership => rw [body] at done; exact returned done
    | compareLog => rw [body] at done; exact compared_log done

def check (p : Program) : Bool :=
  p.all fun x => (execute false x).isSome && (execute true x).isSome

def Verified (p : Program) : Prop := ∀ x ∈ p, ∀ strict, Observed strict x

theorem verified {p} (ok : check p = true) : Verified p := by
  intro x mem strict
  unfold check at ok
  induction mem with
  | head =>
    rw [List.all_cons] at ok
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1
    cases strict
    · exact observed a
    · exact observed b
  | tail _ _ ih => rw [List.all_cons] at ok; exact ih (Bool.and_eq_true_iff.mp ok).2

end JsProof.Test262.EnumerateArguments
