import FlowClassRegExpUnicodeReturn
import FlowLinearIsolate
import Test262RegExpUnicodeExec

/-! After reading a capture from the match array, read the nested
    property on a temporary string exotic. No wrapper escapes. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpUnicodeExec.ExecFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World getter wrapperPrototype)
open StringScripts.StringFlow (Code V fire fires allocate)
open Values (Text Datum)
open RegExpMatch.AccessFlow (load load_effect path_effect resolves)
open RegExpCursor (Context)
open RegExpUnicode (Edition)
variable {h t : World} {i : ObjectId} {book : Edition} {c : Context} {s : Text}

def boxedRead (o : Object) (s : Text) (k : Key) (d : Datum) : Code Unit :=
  (allocate o).bind fun i =>
    (Flow.OrdinaryAccess.get fire i k (primitive s) 1).bind fun
    | .normal (.primitive actual) => expectTrue (Harness.same actual d)
    | _ => .blocked "expected primitive data"

theorem boxed_effect {o : Object} {k actual w e a}
    (entry : o.own k = some (.data (.primitive actual) w e a)) (s d) (h : World) :
    effect (boxedRead o s k d) h =
      if Harness.same actual d then some ((),(h.allocate o).2) else none := by
  have read : Get getter (h.allocate o).2 (h.allocate o).1 k (primitive s) 1
      (.normal (.primitive actual),(h.allocate o).2) :=
    ⟨_,.own (h.node_allocate o) entry,.data⟩
  have seen := Flow.Linear.runs_iff.mp
    ((Flow.OrdinaryAccess.get_iff fires ..).mpr (Objects.get_iff.mp read))
  rw [boxedRead,sequence,allocate,Flow.Linear.emit_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,seen]
  exact Confirms.test ..

def project (s : Text) (k : Key) (d : Datum) : Code Unit := .read fun h =>
  fetch (Assign.wrapper wrapperPrototype (primitive s)) fun o =>
    match o.own k with
    | some (.data (.primitive _) _ _ _) =>
      (Flow.Linear.isolate h (boxedRead o s k d)).bind fun _ => .done ()
    | _ => .blocked "missing own string property"

theorem project_effect (s k d h) : Confirms h (project s k d) (property s k d) := by
  rw [project,property]
  cases Assign.wrapper wrapperPrototype (primitive s) with
  | none => rfl
  | some o =>
    cases entry : o.own k with
    | none => dsimp only [fetch]; rw [entry]; rfl
    | some attr =>
      dsimp only [fetch]
      rw [entry]
      rcases attr with ⟨(actual|_|_),w,e,a⟩|_ <;> try rfl
      dsimp only
      rw [Confirms,effect,sequence,Flow.Linear.isolate_eq,boxed_effect entry]
      cases Harness.same actual d <;> rfl

theorem property_iff {k d} : property s k d = true ↔ Property s k d := by
  refine ⟨projected,?_⟩
  rintro ⟨o,u,w,e,c,made,own,same,_⟩
  have live := (StringIndex.wrapper made k).trans own
  rw [property,made]
  dsimp only
  rw [live]
  exact same

def nestedRead (i : ObjectId) (entry field : Key) (d : Datum) : Code Unit :=
  (load i entry).bind fun
    | .primitive (.text s) => project s field d
    | _ => .blocked "expected a text capture"

theorem nested_effect (i k f d h) :
    Confirms h (nestedRead i k f d) (nested h i k f d) := by
  rw [Confirms,nestedRead,sequence,load_effect,nested]
  cases eq : StringMutation.read h i k with
  | none => rfl
  | some pair =>
    rcases pair with ⟨((_ | _ | _ | _ | s | _) | _ | _),u⟩ <;> try rfl
    have saved := RegExpExecReuse.preserved eq
    subst u
    exact project_effect ..

theorem nested_iff {k f d} : nested h i k f d = true ↔ Nested h i k f d := by
  refine ⟨nested_read,?_⟩
  rintro ⟨s,read,own⟩
  rw [nested,StringMutation.read_iff.mpr read]
  exact property_iff.mpr own

end JsProof.Test262.RegExpUnicodeExec.ExecFlow
