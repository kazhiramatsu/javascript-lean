import FlowClassOrderFrame
import FlowClassComputedDefine

/-! A computed member first evaluates its key, optionally through the
    modeled identity function, then updates its selected target. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ComputedOrder.OrderFlow
open Values Objects Classes.ClassFlow
open Classes (Store)
open Classes.WithComputed (constantBody applyAccess)
open Flow (Runs)

variable {h t : Store} {env : Env} {f : Frame}

def expression (env : Env) (name : Expr) : ProgramStep Key :=
  choose (if name.call then env.call name.operand else some name.operand) fun atom =>
  choose (atom.convert env) .done

theorem expression_iff {name k} :
    Runs machine (expression env name) h k t ↔ name.evaluate env = some k ∧ h = t := by
  rw [expression,choose_iff,Expr.evaluate]
  cases name.call
  all_goals
    constructor
    · rintro ⟨_,called,more⟩
      obtain ⟨_,converted,last⟩ := choose_iff.mp more
      cases last
      exact ⟨repack called converted,rfl⟩
    · rintro ⟨computed,rfl⟩
      obtain ⟨_,called,converted⟩ := unpack computed
      exact ⟨_,called,choose_iff.mpr ⟨_,converted,.done ..⟩⟩

def record (target : ObjectId) (k : Key) (d : Descriptor) : ProgramStep Unit :=
  Classes.ComputedFlow.put target k (fun _ => d)

theorem record_iff {target k d} :
    Runs machine (record target k d) h () t ↔ store h target k d = some t := by
  rw [record,Classes.ComputedFlow.put_iff,store]
  constructor
  · rintro ⟨_,found,rfl⟩
    exact repack found rfl
  · intro done
    obtain ⟨_,found,last⟩ := unpack done
    cases last
    exact ⟨_,found,rfl⟩

def install (f : Frame) (k : Key) : ValueDef → ProgramStep Unit
  | .data s =>
    if f.site = .literal then record f.target k (.fresh (.primitive (.text s)))
    else .blocked "class data initializer"
  | .method s =>
    Classes.ComputedFlow.method f.ctor f.target k .ordinary (constantBody (.text s))
      (decide (f.site = .literal))
  | .generator a b =>
    let body : Classes.GeneratorBody := ⟨[constantBody (.natural a),constantBody (.natural b)],{}⟩
    (.action (fun h => some (Classes.allocateGenerator f.ctor body h))
      "allocate generator" : ProgramStep ObjectId).bind fun id =>
    record f.target k (.data (.object id) true (decide (f.site = .literal)) true)

theorem install_iff {k defn} :
    Runs machine (install f k defn) h () t ↔ f.install h k defn = some t := by
  cases defn with
  | data s =>
    cases f with
    | mk site c p =>
      cases site with
      | literal => exact record_iff
      | _ => exact ⟨fun bad => (by cases bad),fun bad => by cases bad⟩
  | method => exact Classes.ComputedFlow.method_iff
  | generator =>
    dsimp only [install]
    rw [allocate_step,record_iff]
    rfl

def item (env : Env) (f : Frame) (i : Item) : ProgramStep Key :=
  (expression env i.name).bind fun k =>
  (install f k i.value).bind fun _ => .done k

theorem item_iff {i k} :
    Runs machine (item env f i) h k t ↔
      i.name.evaluate env = some k ∧ f.install h k i.value = some t := by
  rw [item,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,left,more⟩
    obtain ⟨computed,rfl⟩ := expression_iff.mp left
    obtain ⟨⟨⟩,_,built,last⟩ := Runs.bind_iff.mp more
    cases last
    exact ⟨computed,install_iff.mp built⟩
  · rintro ⟨computed,built⟩
    exact ⟨_,_,expression_iff.mpr ⟨computed,rfl⟩,Runs.bind_iff.mpr
      ⟨(),_,install_iff.mpr built,.done ..⟩⟩

end JsProof.Test262.ComputedOrder.OrderFlow
