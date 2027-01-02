import FlowClassStringCall
import FlowClassConfirm
import Test262StringBoundGlobalNames

/-! Hoist the complete list of global var declarations before evaluation.
    Declaration installs undefined without calling an inherited setter. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringBoundGlobal.GlobalFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist expectTrue Confirms)
open StringScripts (World getter)
open StringScripts.StringFlow (V Code fire fires)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open TopLevel (varProperty)

def declare (k : Key) : Code Unit :=
  .read fun h => fetch (h.node globalId) fun o =>
    insist ((o.own k).isNone && o.extensible) <|
      .write (h.setNode globalId (o.put k (varProperty .undef))) (.done ())

theorem declare_exact {k h t} :
    Runs machine (declare k) h () t ↔ introduce h k = some t := by
  rw [Flow.Linear.runs_iff,declare,effect,introduce]
  cases h.node globalId with
  | none => constructor <;> intro hit <;> cases hit
  | some o =>
    dsimp only [Option.bind_eq_bind,Option.bind_some,fetch]
    cases ((o.own k).isNone && o.extensible) <;>
      constructor <;> intro hit <;> cases hit <;> rfl

theorem declare_iff {k h t strict} :
    Runs machine (declare k) h () t ↔ Introduced strict h k t := by
  rw [declare_exact]
  refine ⟨fun yes => introduced yes _,?_⟩
  rintro ⟨o,g,found,absent,free,act,rfl,_⟩
  rw [TopLevel.declare_script (env := env o) rfl absent free strict] at act
  cases act
  rw [introduce,found]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [absent,free]
  rfl

def declarations : List String → Code Unit
  | [] => .done ()
  | n::ns => (declare (key n)).bind fun _ => declarations ns

theorem declarations_exact {h ns t} :
    Runs machine (declarations ns) h () t ↔ declareAll h ns = some t := by
  induction ns generalizing h with
  | nil =>
    rw [declarations,declareAll]
    constructor <;> intro hit <;> cases hit <;> constructor
  | cons n ns ih =>
    rw [declarations,declareAll,Runs.bind_iff,Option.bind_eq_bind,Assign.bind_some_iff]
    exact ⟨fun ⟨_,u,d,r⟩ => ⟨u,declare_exact.mp d,ih.mp r⟩,
      fun ⟨u,d,r⟩ => ⟨(),u,declare_exact.mpr d,ih.mpr r⟩⟩

theorem declarations_iff {h ns t strict} :
    Runs machine (declarations ns) h () t ↔ Declared strict h ns t := by
  refine ⟨fun yes => declared (declarations_exact.mp yes) strict,?_⟩
  intro all
  induction all with
  | done => exact .done
  | more first _ ih => exact .bind (declare_iff.mpr first) ih

end JsProof.Test262.StringBoundGlobal.GlobalFlow
