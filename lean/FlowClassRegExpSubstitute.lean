import FlowClassRegExpReference

/-! Call a functional replacement with undefined as its receiver and the original groups value. Only text templates apply ToObject and scan their named references. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.ReplacementSchedule
open Objects
open Values (Text)
open ObjectEffect (Code next)
open Effect (Implements)
open PatternProtocol (Models Methods)
open RegExpReplace (Capture Captures Material)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {ops : RegExpExec.Ops S}

open RegExpReplace (Mode Boxer)

def call (m : Methods S Q R) (ops : RegExpExec.Ops S) (s : Text) (d : Material)
    (f : Objects.Value) :=
  next (m.conversion.call f .undef (RegExpReplace.parameters s d))
    (PatternActions.text m.conversion ops.strings)

theorem call_iff (ok : Models sys m ops) (s d f) :
    Implements sys (call m ops s d f) (RegExpReplace.functional ops s d f) :=
  proceed (ok.conversion.call f .undef _) (fun v =>
    PatternActions.text_iff (ops := ops.strings) ok.conversion v)

def groups (box : Boxer S) (v : Objects.Value) : Code S Q R (Option ObjectId) :=
  if v = .undef then .done (.normal none)
  else if v = .primitive .null then .done .typeError
  else match v with
    | .object i => .done (.normal (some i))
    | _ => (Plan.action (fun h => box h v) "groups wrapper").bind fun i =>
        .done (.normal (some i))

theorem groups_iff (box : Boxer S) (v) :
    Implements sys (groups (Q := Q) (R := R) box v)
      (fun h => RegExpReplace.asGroups box h v) := by
  have wrap (x : Objects.Value) :
      Implements sys ((Plan.action (fun h => box h x) "groups wrapper").bind fun i =>
        .done (Objects.Completion.normal (some i)))
      (fun h => (box h x).map fun p => (.normal (some p.1),p.2)) := by
    intro h a t
    rw [Runs.bind_iff]
    constructor
    · rintro ⟨i,u,done,ret⟩
      cases ret
      rw [Runs.action_iff] at done
      dsimp only
      rw [done]
      rfl
    intro ok
    obtain ⟨⟨i,u⟩,made,eq⟩ := Assign.map_some ok
    cases eq
    exact ⟨i,u,Runs.action_iff.mpr made,.done⟩
  intro h out t
  dsimp only
  unfold groups RegExpReplace.asGroups
  by_cases absent : v = .undef
  · rw [ite_eq_left absent,ite_eq_left absent]
    exact Implements.done _
  rw [ite_eq_right absent,ite_eq_right absent]
  by_cases nilValue : v = .primitive .null
  · rw [ite_eq_left nilValue,ite_eq_left nilValue]
    exact Implements.done _
  rw [ite_eq_right nilValue,ite_eq_right nilValue]
  cases v with
  | object => exact Implements.done _
  | symbol | primitive => exact wrap _

def substitute (m : Methods S Q R) (ops : RegExpExec.Ops S) (box : Boxer S)
    (s : Text) (d : Material) : Mode → Code S Q R Text
  | .function f => call m ops s d f
  | .template template => next (groups box d.groups) fun g =>
    expand m ops s d g template.length template

theorem substitute_iff (ok : Models sys m ops) (box s d mode) :
    Implements sys (substitute m ops box s d mode)
      (fun h => RegExpReplace.replacement ops box s d h mode) := by
  cases mode with
  | function f => exact call_iff ok s d f
  | template template =>
    exact proceed (groups_iff box d.groups) fun g => expand_iff ok s d g _ template

end JsProof.Flow.ReplacementSchedule
