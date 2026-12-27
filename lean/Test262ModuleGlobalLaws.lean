import Test262ModuleGlobalPass

/-!
Frame properties for lexical writes, global references and aliased imports.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleGlobal
open Values

open ModuleLive

theorem here (key : String) (p : Property) (props : Properties) :
    find key ((key,p)::props) = some p := by
  rw [find,ite_eq_left rfl]

theorem elsewhere {x key : String} (distinct : x ≠ key) (p : Property) (props : Properties) :
    find x ((key,p)::props) = find x props := by
  rw [find,ite_eq_right distinct]

-- Reading an absent property and reading an own undefined-valued
-- property give the same result, but their descriptors differ.
theorem absent_vs_undefined {key ps} (missing : find key ps = none) :
    observe ps key .absent = some true ∧
    readData key ps = some .undef ∧
    observe ((key,.data .undef)::ps) key .absent = some false ∧
    readData key ((key,.data .undef)::ps) = some .undef := by
  simp only [observe,readData,missing,here]
  exact ⟨rfl,True.intro,rfl,True.intro⟩

theorem literal_effect (ps : Properties) (owner key : String) (d : Datum) :
    ∃ next, assign ps owner key (.literal d) = some next ∧
      readData key next = some d ∧ observe next key .absent = some false ∧
      ∀ x, x ≠ key → find x next = find x ps := by
  refine ⟨(key,.data d)::ps,rfl,?_,?_,fun _ h => elsewhere h _ _⟩
  · unfold readData
    rw [here]
  · rw [observe,here]
    rfl

-- This applies to every successful declaration or assignment as well
-- as calls that mutate a captured binding in a different module.
theorem lexical_frame {host db owner s cmd last}
    (h : step host db owner s (.core cmd) = some last) :
    last.props = s.props ∧ last.helpers = s.helpers := by
  rw [step] at h
  obtain ⟨_,_,result⟩ := Objects.Assign.bind_some_iff.mp h
  cases result
  exact ⟨rfl,rfl⟩

theorem lexical_sequence {host db owner s last} {cmds : Code}
    (run : Steps host db owner s (cmds.map Action.core) last) :
    last.props = s.props := by
  induction cmds generalizing s with
  | nil =>
    cases run
    rfl
  | cons cmd rest ih =>
    cases run with
    | next first tail => exact (ih tail).trans (lexical_frame (host := host) first).1

theorem alias {s owner x} (bound : get s.locals ⟨owner,x⟩ = some (.value .globalObject))
    (h : Host) : access h owner s (.alias x) = some s := by
  rw [access,bound]
  rfl

theorem capture_effect {s : World} {owner x v}
    (writable : slot ⟨owner,x⟩ s.locals = some (.direct true (some v))) (db : Modules.Table) :
    ∃ next, step standard db owner s (.capture x .helper) = some next ∧
      get next.locals ⟨owner,x⟩ = some (.value .globalObject) ∧
      next.props = s.props ∧ next.helpers = s.helpers + 1 := by
  let after := put s.locals ⟨owner,x⟩ (.direct true (some .globalObject))
  refine ⟨⟨after,s.props,s.helpers+1⟩,?_,?_,rfl,rfl⟩
  · rw [step]
    refine Objects.Assign.bind_some_iff.mpr ⟨_,same_object .helper,?_⟩
    change (normal (setValue s.locals ⟨owner,x⟩ .globalObject) >>= _) = _
    refine Objects.Assign.bind_some_iff.mpr ⟨after,?_,rfl⟩
    unfold setValue
    rw [writable]
    rfl
  · change ModuleLive.get after ⟨owner,x⟩ = _
    unfold ModuleLive.get after
    rw [ModuleLive.here]
    change localRead _ _ = _
    unfold localRead
    rw [ModuleLive.here]
    rfl

-- The receiver of a call may live in another module. Only the defining
-- module's variable is updated. All imports of that location stay live.
theorem callback_live {s : World} {key aliasKey target old d}
    (hook : find key s.props = some (.update target d))
    (link : slot aliasKey s.locals = some (.indirect target))
    (mutable : slot target s.locals = some (.direct true (some old))) :
    ∃ next, invoke s key = some next ∧ next.props = s.props ∧
      get s.locals aliasKey = some (.value old) ∧
      get next.locals aliasKey = some (.value (.scalar d)) ∧
      slot aliasKey next.locals = some (.indirect target) := by
  obtain ⟨locals,before,write,after,still⟩ := live_change link mutable (.scalar d)
  refine ⟨{s with locals},?_,rfl,before,after,still⟩
  rw [invoke,hook]
  simp only [write]
  rfl

theorem proto_is_inherited :
    allowedCheck "__proto__" .absent = true ∧ fresh "__proto__" = false ∧
    allowedCheck "__proto__" (.same .undef) = false := by
  exact ⟨rfl,rfl,rfl⟩

end JsProof.Test262.ModuleGlobal
