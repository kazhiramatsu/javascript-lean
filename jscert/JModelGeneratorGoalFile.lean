import JModelGeneratorGoalRealm
import JModelGeneratorGoalResume
import JModelGeneratorGoalDefer

/-!
The constructor graph and SyntaxError graph are separate projections of
the registered fresh realm. Heap identities are compared only within a
projection. In the exception graph the actual result of the first throw
is the input to the second lookup or generator resumption.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.DynamicGoal
open Test262 GeneratorGoal Flow.Linear AsyncMachine
open GeneratorMeta (Store generatorCtor)
open GeneratorEnter (stage)
open Values (Text)

abbrev syntaxCtor := Objects.Completion.normal (Objects.Value.object error.ctor)

theorem after_check {k : Family} {xs : List Text} {i : Site} {s t : Store}
    (h : Ends (check k xs i) s syntaxCtor t) : t = (thrown s).2 := by
  obtain ⟨_,_,step,read⟩ := AsyncMachine.bind.mp h
  obtain ⟨_,rfl,rfl⟩ := raised.mp step
  rw [identityRead,action_iff] at read
  obtain ⟨_,_,value⟩ := Objects.get_iff.mpr read
  generalize Option.map Objects.Found.descriptor _ = desc at value
  rw [Objects.read_iff] at value
  cases desc with
  | none => cases value
  | some d =>
    cases d with
    | data => cases value; rfl
    | accessor getter => cases getter <;> cases value

def Pair (k : Family) (a b : List Text) (seed : Store) :=
  ∃ h, Ends (check k a .body) seed syntaxCtor h ∧
    Ends (check k b .parameters) h syntaxCtor (thrown h).2

def Nested (b c : List Text) (seed : Store) :=
  ∃ h, Ends (check .generator b .combined) seed syntaxCtor h ∧
    Flow.VM.Trace (system c).expand (Flow.VM.start resumeAndCheck (beginAt h))
      (Flow.VM.start (.done syntaxCtor) (raisedAt (stage h).h))

theorem pair_iff {k : Family} {a b : List Text} {h : Store} :
    Pair k a b h ↔ Caught k a .body h ∧ Caught k b .parameters (thrown h).2 := by
  constructor
  · rintro ⟨_,one,two⟩
    rw [after_check one] at two one
    exact ⟨caught_iff.mp one,caught_iff.mp two⟩
  · rintro ⟨one,two⟩
    exact ⟨_,caught_iff.mpr one,caught_iff.mpr two⟩

theorem nested_iff {b c : List Text} {h : Store} :
    Nested b c h ↔ Caught .generator b .combined h ∧ SyntaxError .generator c .combined ∧
      Enters c (thrown h).2 := by
  constructor
  · rintro ⟨_,one,two⟩
    rw [after_check one] at two one
    exact ⟨caught_iff.mp one,enter_iff.mp two⟩
  · rintro ⟨one,two⟩
    exact ⟨_,caught_iff.mpr one,enter_iff.mpr two⟩

def Completed (helper : Bool) : GeneratorGoal.Program → Prop
  | .pair k a b =>
    helper = false ∧
    (∃ h, Ends (select k) (initial k .plain) k.ctor h ∧ (h.role k.ctor).callable = true) ∧
    Pair k a b ErrorFamily.initial
  | .enclosing a b c =>
    helper = false ∧
    (∃ h, Ends (load false) (seed false) () h ∧
      h.read generatorName = some (.object generatorCtor) ∧
      (h.role generatorCtor).callable = true ∧
      ∃ f, Ends (defer h a) h.heap f f.heap) ∧
    Nested b c ErrorFamily.initial
  | .probe => helper = true ∧
    ∃ id h, Ends probe (seed true) id h ∧ AsyncIntrinsic.Result h id

theorem completed {helper : Bool} {p : GeneratorGoal.Program} :
    Completed helper p ↔ Passed helper p := by
  cases p with
  | pair =>
    exact and_congr Iff.rfl (and_congr
      (exists_congr fun _ => and_congr selected Iff.rfl) pair_iff)
  | enclosing =>
    exact and_congr Iff.rfl (and_congr (exists_congr fun _ =>
      and_congr loaded (and_congr Iff.rfl (and_congr Iff.rfl created_iff))) nested_iff)
  | probe => exact and_congr Iff.rfl constructor

theorem file {helper strict : Bool} {src : String} :
    Accepted machine ErrorFamily.initial lexAll parse strict src (Completed helper) ↔
      GeneratorGoal.Pass helper strict src := by
  rw [accepted_iff,GeneratorGoal.Pass]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl completed)

end JsProof.JSCert.Registered.DynamicGoal
