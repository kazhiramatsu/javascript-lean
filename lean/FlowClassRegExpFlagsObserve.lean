import FlowClassRegExpFlagsInvoke

/-! An exception assertion observes a constructor read. The classifier's
    fixed prototype layout is sufficient for that assertion. The read
    itself is the precise requirement on a general intermediate heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegexpFlags.AggregateFlow
open Objects
open Values (Text Datum)
open RegExpFlags (Flag)
open Flow.Linear (machine sequence emit fetch insist expectTrue effect_of_implements Confirms)
open Flow.Linear.Gate (receiving allowed)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open StringFlags (accessor prototype)
open PrimitiveHome (key)
open Flow.OrdinaryAccess (get_iff)
open Flow.Linear renaming effect → eval

theorem object_read {h i k v n j t} (hit : Get getter h i k v n (.normal (.object j),t)) :
    t = h := by
  obtain ⟨_,_,read⟩ := hit
  rw [Objects.read_iff] at read
  generalize Option.map Found.descriptor _ = d at read
  rcases d with _|(_|⟨_|fn,_,_,_⟩)
  · cases read
  · cases read; rfl
  · cases read
  dsimp only [readDescriptor,getter] at read
  cases stored : StringFlags.builtin fn with
  | some f =>
    rw [stored] at read
    exact congrArg Prod.snd read.symm
  | none =>
    rw [stored] at read
    cases eq : h.extra.hooks.find? (fun p => p.1 == fn) with
    | none => rw [eq] at read; cases read
    | some entry =>
      rw [eq] at read
      rcases entry with ⟨_,_|_⟩ <;> cases read

def constructor (i : ObjectId) : Act Unit :=
  (Flow.OrdinaryAccess.get handler i (key "constructor") (.object i) 2).bind fun v =>
    expectTrue (decide (v = .normal (.object 5)))

theorem constructor_iff {h i t} :
    Flow.Runs machine (constructor i) h () t ↔
      Get getter h i (key "constructor") (.object i) 2 (.normal (.object 5),h) ∧ t = h := by
  rw [constructor,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨v,u,first,last⟩
    obtain ⟨eq,rfl⟩ := (Confirms.test _ _).run.mp last
    cases of_decide_eq_true eq
    have seen := Objects.get_iff.mpr ((get_iff handles _ _ _ _).mp first)
    cases object_read seen
    exact ⟨seen,rfl⟩
  rintro ⟨seen,rfl⟩
  exact ⟨_,_,(get_iff handles _ _ _ _).mpr (Objects.get_iff.mp seen),
    (Confirms.test _ _).run.mpr ⟨rfl,rfl⟩⟩

def expect (result : Objects.Completion V) : Expected → Act Unit
  | .returned text => expectTrue (decide (result = .normal (.primitive (.text text))))
  | .typeError => expectTrue (decide (result = .typeError))
  | .log units => match result with
    | .normal _ => .read fun h => expectTrue (decide (h.extra.emitted = units))
    | _ => .blocked "log on an abrupt result"
  | .harness => match result with
    | .throwValue (.object i) => constructor i
    | _ => .blocked "expected a thrown object"

theorem expect_iff {v h test t} :
    Flow.Runs machine (expect v test) h () t ↔ Observed (v,h) test ∧ t = h := by
  constructor
  · intro ran
    cases test with
    | returned text =>
      obtain ⟨ok,eq⟩ := (Confirms.test _ _).run.mp ran
      exact ⟨.returned (of_decide_eq_true ok),eq⟩
    | typeError =>
      obtain ⟨ok,eq⟩ := (Confirms.test _ _).run.mp ran
      exact ⟨.error (of_decide_eq_true ok),eq⟩
    | log units =>
      cases v with
      | normal a =>
        rw [expect,Flow.Runs.read_iff] at ran
        obtain ⟨ok,eq⟩ := (Confirms.test _ _).run.mp ran
        exact ⟨.log rfl (of_decide_eq_true ok),eq⟩
      | _ => cases ran
    | harness =>
      cases v with
      | throwValue obj =>
        cases obj with
        | object i =>
          obtain ⟨ok,eq⟩ := constructor_iff.mp ran
          exact ⟨.harness rfl ok,eq⟩
        | _ => cases ran
      | _ => cases ran
  rintro ⟨ok,rfl⟩
  cases ok with
  | returned eq | error eq => exact (Confirms.test _ _).run.mpr ⟨decide_eq_true eq,rfl⟩
  | log eq units =>
    cases eq
    exact .read ((Confirms.test _ _).run.mpr ⟨decide_eq_true units,rfl⟩)
  | harness eq read =>
    cases eq
    exact constructor_iff.mpr ⟨read,rfl⟩

end JsProof.Test262.RegexpFlags.AggregateFlow
