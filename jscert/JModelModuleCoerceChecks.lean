import JModelModuleCoerceCast

/-!
Run all four assertions in sequence. Each conversion starts in its
own namespace heap. Only successful SameValue comparisons contribute
to the returned list of ordered lookup and call traces.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.CoerceChecks
open Test262 Test262.DynamicCoerce
open Objects.Conversion (Hint)
open Values (Datum)
open Flow (Runs)
open Flow.Linear (machine effect insist)
variable {W : Type} {w z : W} {v a b : View} {hint : Hint} {d : Datum}
  {log : Trace} {effects : List Trace} {p : DynamicCoerce.Program}

def compare (v : View) (hint : Hint) (target : Datum) : Flow.Linear.Code W Trace :=
  (CoerceCast.convert v hint).bind fun (actual,log) =>
    insist (Harness.same actual target) (.done log)

theorem compare_eq (w : W) :
    effect (compare v hint d) w = (assertion v hint d).map (fun log => (log,w)) := by
  rw [compare,Flow.Linear.sequence,CoerceCast.convert_eq,assertion]
  cases DynamicCoerce.cast v hint with
  | none => rfl
  | some pair =>
    obtain ⟨actual,log⟩ := pair
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
    cases Harness.same actual d <;> rfl

theorem compare_iff : Runs machine (compare v hint d) w log z ↔
    DynamicCoerce.cast v hint = some (d,log) ∧ w = z := by
  rw [compare,Runs.bind_iff]
  constructor
  · rintro ⟨⟨actual,trace⟩,mid,ran,ok⟩
    obtain ⟨eq,rfl⟩ := CoerceCast.convert_iff.mp ran
    cases same : Harness.same actual d with
    | false =>
      change Runs machine (insist (Harness.same actual d) (.done trace)) w log z at ok
      rw [same] at ok
      cases ok
    | true =>
      change Runs machine (insist (Harness.same actual d) (.done trace)) w log z at ok
      rw [same] at ok
      obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp ok
      rw [← (Harness.same_iff _ _).mp same]
      exact ⟨eq,rfl⟩
  · rintro ⟨eq,rfl⟩
    refine ⟨(d,log),w,CoerceCast.convert_iff.mpr ⟨eq,rfl⟩,?_⟩
    dsimp only
    rw [(Harness.same_iff _ _).mpr rfl]
    exact Runs.done_iff.mpr ⟨rfl,rfl⟩

def allFour (p : DynamicCoerce.Program) (a b : View) : Flow.Linear.Code W (List Trace) :=
  (compare a .string p.left.preferred).bind fun x =>
    (compare a .number p.left.alternate).bind fun y =>
      (compare b .number p.right.preferred).bind fun z =>
        (compare b .string p.right.alternate).bind fun w => .done [x,y,z,w]

theorem allFour_eq (w : W) :
    effect (allFour p a b) w = (checks p a b).map (fun logs => (logs,w)) := by
  rw [allFour,checks,Flow.Linear.sequence,compare_eq]
  cases assertion a .string p.left.preferred with
  | none => rfl
  | some =>
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
    rw [Flow.Linear.sequence,compare_eq]
    cases assertion a .number p.left.alternate with
    | none => rfl
    | some =>
      dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
      rw [Flow.Linear.sequence,compare_eq]
      cases assertion b .number p.right.preferred with
      | none => rfl
      | some =>
        dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
        rw [Flow.Linear.sequence,compare_eq]
        cases assertion b .string p.right.alternate <;> rfl

theorem allFour_iff :
    Runs machine (allFour p a b) w effects z ↔ checks p a b = some effects ∧ w = z := by
  rw [Flow.Linear.runs_iff,allFour_eq]
  cases checks p a b with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h.1⟩
  | some => exact ⟨fun eq => by cases eq; exact ⟨rfl,rfl⟩,
      fun ⟨eq,same⟩ => by cases eq; cases same; rfl⟩

theorem observed_iff :
    Runs machine (allFour p a b) () logs () ↔
      Observed a .string p.left ∧ Observed b .number p.right := by
  constructor
  · intro ran
    obtain ⟨x,u,c₁,ran⟩ := Runs.bind_iff.mp ran
    obtain ⟨y,v,c₂,ran⟩ := Runs.bind_iff.mp ran
    obtain ⟨z,w,c₃,ran⟩ := Runs.bind_iff.mp ran
    obtain ⟨d,_,c₄,ran⟩ := Runs.bind_iff.mp ran
    have eq := (Runs.done_iff.mp ran).1
    cases eq
    exact ⟨CoerceCast.checks_iff.mp ⟨CoerceCast.convert_iff.mpr (compare_iff.mp c₁),
      CoerceCast.convert_iff.mpr (compare_iff.mp c₂)⟩,
      CoerceCast.checks_iff.mp ⟨CoerceCast.convert_iff.mpr (compare_iff.mp c₃),
      CoerceCast.convert_iff.mpr (compare_iff.mp c₄)⟩⟩
  · rintro ⟨l,r⟩
    exact allFour_iff.mpr ⟨confirms l r,rfl⟩

end JsProof.JSCert.Registered.CoerceChecks
