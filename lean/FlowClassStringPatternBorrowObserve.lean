import FlowClassStringPatternBorrowCall

/-! Read the actual match array before resolving String for an
    expected text. A rendered expectation carries a separate round
    trip to the canonical number, including zero normalization. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternBorrow.BorrowFlow
open Objects
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World)
open StringScripts.StringFlow (Code V fire fires basic basic_effect)
open RegExpMatch.AccessFlow (path path_effect resolves check_effect checked assign assign_effect assigned)
open PrimitiveHome (key)
open Values (Text Number)

open RegExpMatch.AccessFlow (load)
open StringPatternValues (Field)
open StringPatternValues.ValueFlow (load_iff)

def projection (v : V) : Option Field → Code V
  | none => .done v
  | some k => match v with
    | .object i => load i (k.key 0)
    | _ => .blocked "result object needed"

theorem projection_iff {v k h y t} :
    Flow.Runs machine (projection v k) h y t ↔ Projected h v k y ∧ t = h := by
  constructor
  · intro ran
    cases k with
    | none => cases ran; exact ⟨.raw,rfl⟩
    | some =>
      cases v with
      | object =>
        obtain ⟨read,rfl⟩ := load_iff.mp ran
        exact ⟨.field read,rfl⟩
      | _ => cases ran
  rintro ⟨seen,rfl⟩
  cases seen with
  | raw => exact .done
  | field read => exact load_iff.mpr ⟨read,rfl⟩

def render : V → Code V
  | .primitive (.number n) => fetch (NumberText.render n) fun s => .done (.primitive (.text s))
  | _ => .blocked "Number receiver needed"

theorem render_iff {r h y t} :
    Flow.Runs machine (render r) h y t ↔
      ∃ n s, r = .primitive (.number n) ∧ NumberText.render n = some s ∧
        y = .primitive (.text s) ∧ t = h := by
  constructor
  · intro ran
    cases r with
    | primitive d =>
      cases d with
      | number n =>
        rw [render] at ran
        cases got : NumberText.render n <;> rw [got] at ran <;> cases ran
        exact ⟨_,_,rfl,got,rfl,rfl⟩
      | _ => cases ran
    | _ => cases ran
  rintro ⟨n,s,rfl,got,rfl,rfl⟩
  rw [render,got]
  exact .done

def expectation (f : Frame) : Expected → Code V
  | .constant d => .done (.primitive d)
  | .rendered => (RegExpMatch.AccessFlow.check StringPattern.stringBinding).bind fun _ =>
    render f.receiver

theorem expectation_iff {f want h z t} :
    Flow.Runs machine (expectation f want) h z t ↔ ExpectedValue f h want z ∧ t = h := by
  constructor
  · intro ran
    cases want with
    | constant => cases ran; exact ⟨.constant,rfl⟩
    | rendered =>
      obtain ⟨_,_,found,read⟩ := Flow.Runs.bind_iff.mp ran
      obtain ⟨hit,rfl⟩ := (check_effect ..).run.mp found
      obtain ⟨_,_,eq,cast,rfl,rfl⟩ := render_iff.mp read
      exact ⟨.rendered (checked.mp hit) eq cast (NumberText.roundtrip cast),rfl⟩
  rintro ⟨got,rfl⟩
  cases got with
  | constant => exact .done
  | rendered read eq cast _ =>
    exact .bind ((check_effect ..).run.mpr ⟨checked.mpr read,rfl⟩)
      (render_iff.mpr ⟨_,_,eq,cast,rfl,rfl⟩)

end JsProof.Test262.StringPatternBorrow.BorrowFlow
