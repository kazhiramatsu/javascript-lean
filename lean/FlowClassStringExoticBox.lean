import FlowClassNoAccessors
import FlowClassConfirm
import Test262StringExotic

/-! The explicit wrapper resolves String and its prototype first.
    Primitive access uses only the temporary box. Both forms preserve the
    payload and allocate the same indexed properties in this realm. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringExotic.ExoticFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms fetch insist)
open Flow.OrdinaryAccess (get set)
open Flow.NoAccessors (forbid)
open BoxedBrand (Receiver Family State World initial freshId boxing)
open Values (Text Datum Number)
open PrimitiveHome (key)

abbrev Code := Flow.Linear.Code World
abbrev silent := Flow.ObjectWrapper.reject (S := State)

def resolvesTo (i : ObjectId) (name : String) (want : ObjectId) : Code Unit :=
  (get silent i (key name) (.object i) 1).bind fun reply =>
    expectTrue (decide (reply = .normal (.object want)))

theorem resolves_to {i name want h} (seen : BoxedBrand.Reads h i name want) :
    Runs machine (resolvesTo i name want) h () h :=
  .bind (Flow.NoAccessors.read_iff.mpr seen) ((Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩)

def box (p : Setup) : Code Unit :=
  (expectTrue (Receiver.string p.text).valid).bind fun _ =>
  (if p.construct then (resolvesTo 1 "String" Family.string.ctor).bind fun _ =>
      resolvesTo Family.string.ctor "prototype" Family.string.proto
    else .done ()).bind fun _ =>
    (Flow.PropertyTransfer.compile (Flow.ObjectWrapper.handler boxing)
      (Assign.toObject (.primitive (.text p.text)))).bind fun response =>
      expectTrue (decide (response.1 = .normal freshId))

theorem valid_iff {s} : (Receiver.string s).valid = true ↔ Created s := by
  refine ⟨created,?_⟩
  intro ok
  have limit := Nat.le_trans ok.size (by decide : Arrays.maxLength ≤ 9007199254740991)
  have yes := (Strings.allowed_iff (s := s)).mpr ⟨ok.valid,limit⟩
  change decide (s.length ≤ 4294967295 ∧ s.all (fun u => u < 65536)) = true
  exact decide_eq_true ⟨ok.size,((Bool.and_eq_true ..).mp yes).1⟩

theorem boxed (p : Setup) (made : Created p.text) :
    Runs machine (box p) initial () (heap p.text) := by
  have temp := Flow.VM.execution_iff.mp ((Flow.PropertyTransfer.execution_iff
    (Flow.ObjectWrapper.handles boxing)).mpr made.temporary)
  refine .bind ((Confirms.test ..).run.mpr ⟨valid_iff.mpr made,rfl⟩)
    (.bind (a := ()) ?_ (.bind temp ((Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩)))
  cases p.construct
  · exact .done
  · exact .bind (resolves_to made.constructorName) (resolves_to made.proto)

theorem box_iff {p t} : Runs machine (box p) initial () t ↔ Created p.text ∧ t = heap p.text := by
  constructor
  · intro ran
    obtain ⟨_,_,check,_⟩ := Runs.bind_iff.mp ran
    have made := valid_iff.mp ((Confirms.test ..).run.mp check).1
    exact ⟨made,congrArg Prod.snd (Option.some.inj
      ((Flow.Linear.runs_iff.mp ran).symm.trans (Flow.Linear.runs_iff.mp (boxed p made))))⟩
  rintro ⟨made,rfl⟩
  exact boxed p made

end JsProof.Test262.StringExotic.ExoticFlow
