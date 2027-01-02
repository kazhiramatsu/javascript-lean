import JModelArrayLockVisit

/-!
Every registered factory produces a unique object. On that object
all selected indices are both past the last element and below the
non-index sentinel. The modes restrict ordinary assignment to exactly
the parsed strictness, leaving Reflect and Object independent of it.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayLockVM
open Objects Test262
open ArrayLocked (Factory Made Action PerFactory Proposal)
variable {p : ArrayLocked.Program} {mode : Option Bool} {f : Factory} {a : Action}

def Selected (o : Object) (n i : Nat) :=
  n ≤ i ∧ i < Arrays.maxLength ∧ ∀ S : Type, Report S o n i

def Built (p : ArrayLocked.Program) (f : Factory) :=
  ∃ o, Made f o ∧ Arrays.Locked.Ready o f.size ∧ Visits (p.indices f) (Selected o f.size)

theorem built_iff : Built p f ↔ PerFactory p f :=
  exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    visits_iff fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun _ => report_iff

def Method : Action → Prop
  | .assign strict v => Arrays.Locked.result strict (.primitive v) =
      if strict then .typeError else .normal (.primitive v)
  | .reflect _ expected => expected = .flag false
  | .define entries expected =>
    expected = .flag false ∧ 0 < entries.length ∧
    Visits entries (fun d => d.fields.valid = true) ∧
    Objects.Properties.Method.reflect.result 2 false = .normal (.primitive expected) ∧
    Objects.Properties.Method.object.result 2 false = .typeError

theorem method_iff : Method a ↔ a.Correct := by
  cases a with
  | assign | reflect => exact Iff.rfl
  | define _ _ =>
    exact and_congr_right fun _ => and_congr_right fun _ =>
      and_congr (visits_iff fun _ => Iff.rfl) Iff.rfl

def Checked (mode : Option Bool) (p : ArrayLocked.Program) :=
  p.action.mode = mode ∧ p.present = .flag false ∧ 0 < p.makers.length ∧
    Method p.action ∧ Visits p.makers (Built p) ∧ ∀ f ∈ p.makers, f.good = true

theorem checked_iff : Checked mode p ↔ ArrayLocked.Passed mode p := by
  constructor
  · rintro ⟨same,own,nonempty,method,visits,fit⟩
    exact ⟨same,own,nonempty,method_iff.mp method,
      (visits_iff fun _ => built_iff).mp visits,fit⟩
  · intro ok
    exact ⟨ok.matchesMode,ok.hasOwn,ok.nonempty,method_iff.mpr ok.correct,
      (visits_iff fun _ => built_iff).mpr ok.complete,ok.within⟩

theorem indices (ok : Checked mode p) (member : f ∈ p.makers) :
    ∃ o, Made f o ∧ (∀ other, Made f other → other = o) ∧
      Visits (p.indices f) (Selected o f.size) ∧
      ∀ i ∈ p.indices f, (Assign.indexKey i).arrayIndex = some i ∧
        ∀ S : Type, Report S o f.size i := by
  obtain ⟨o,made,_,each⟩ := ok.2.2.2.2.1.covers f member
  refine ⟨o,made,fun _ also => Option.some.inj
    ((ArrayLocked.make_iff.mpr also).symm.trans (ArrayLocked.make_iff.mpr made)),each,?_⟩
  intro i mem
  obtain ⟨_,bound,reports⟩ := each.covers i mem
  exact ⟨Arrays.indexKey_parses bound,reports⟩

theorem definitions (ok : Checked mode p) {ds result} (method : p.action = .define ds result)
    (member : f ∈ p.makers) {i} (index : i ∈ p.indices f) :
    mode = none ∧ result = .flag false ∧ ∃ o, Made f o ∧
      ∀ {S : Type} (s : S) (call : Calls S), Visits ds fun d =>
        Preserved s call o f.size i d .object ∧ Preserved s call o f.size i d .reflect := by
  have same := ok.1
  have good := ok.2.2.2.1
  rw [method,Method] at good
  rw [method] at same
  obtain ⟨o,made,_,_,rows⟩ := indices ok member
  refine ⟨same.symm,good.1,o,made,?_⟩
  intro S s call
  have r := (rows i index).2 S
  apply (visits_iff fun _ => Iff.rfl).mpr
  exact ArrayLocked.Each.complete good.2.2.1.fits fun d _ =>
    ⟨r.property s call d .object,r.property s call d .reflect⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {s : W}
    {strict : Bool} {src : String} :
    ArrayLocked.Pass mode strict src ↔ (mode = none ∨ mode = some strict) ∧
      Accepted sys s ArrayLocked.lexAll ArrayLocked.parse strict src (Checked mode) :=
  and_congr_right fun _ => Series.file (fun _ => checked_iff.symm)

end JsProof.JSCert.Registered.ArrayLockVM
