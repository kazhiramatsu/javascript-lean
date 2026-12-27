import Test262PromiseExecutorSyntax

/-!
ECMA-262 (2025) §27.2.1.5 uses the two captured values themselves as guards. Calling the executor with undefined for both values leaves the cells writable. Construct must complete before callability is checked. A second call after either value was set aborts the constructor at that call site.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseExecutor
def Param.missing : Param → Bool
  | .undef => true
  | _ => false

def Param.callable : Param → Bool
  | .callback => true
  | _ => false

def Arguments.cells : Arguments → Cells
  | .noArgs => {}
  | .single x => ⟨x,.undef⟩
  | .both x y => ⟨x,y⟩

def Cells.vacant (c : Cells) := c.resolve.missing && c.reject.missing

def Cells.callable (c : Cells) := c.resolve.callable && c.reject.callable

def Cells.guardWrite (c : Cells) : Option Failure :=
  if !c.resolve.missing then some .occupiedResolve
  else if !c.reject.missing then some .occupiedReject
  else none

def Cells.validate (c : Cells) : Option Failure :=
  if !c.resolve.callable then some .badResolve
  else if !c.reject.callable then some .badReject
  else none

theorem Cells.writable (c : Cells) : c.guardWrite = none ↔ c.vacant = true := by
  unfold guardWrite vacant
  cases c.resolve.missing <;> cases c.reject.missing <;> decide

theorem Cells.well_formed (c : Cells) : c.validate = none ↔ c.callable = true := by
  unfold validate callable
  cases c.resolve.callable <;> cases c.reject.callable <;> decide

theorem Cells.blank (c : Cells) : c.vacant = true ↔ c = {} := by
  constructor
  · cases c with
    | mk x y => cases x <;> cases y <;> intro h <;> first | rfl | cases h
  · rintro rfl
    rfl

theorem Cells.supplied (c : Cells) : c.callable = true ↔ c = ⟨.callback,.callback⟩ := by
  constructor
  · cases c with
    | mk x y => cases x <;> cases y <;> intro h <;> first | rfl | cases h
  · rintro rfl
    rfl

theorem Cells.early {c : Cells} {f : Failure} (h : c.guardWrite = some f) : f.during = true := by
  unfold guardWrite at h
  generalize c.resolve.missing = x at h
  generalize c.reject.missing = y at h
  cases x <;> cases y <;> cases h <;> rfl

theorem Cells.late {c : Cells} {f : Failure} (h : c.validate = some f) : f.during = false := by
  unfold validate at h
  generalize c.resolve.callable = x at h
  generalize c.reject.callable = y at h
  cases x <;> cases y <;> cases h <;> rfl

def Snapshot.append (s : Snapshot) (text : Values.Text) : Snapshot :=
  {s with checkpoint := s.checkpoint ++ text}

def Snapshot.log (s : Snapshot) (a : Arguments) : Snapshot :=
  {s with invoked := s.invoked ++ [a]}

def Snapshot.store (s : Snapshot) (a : Arguments) : Snapshot :=
  {s.log a with cells := a.cells}

def Snapshot.finish (s : Snapshot) : Completion := ⟨s,s.cells.validate⟩

def Snapshot.interrupt (s : Snapshot) (a : Arguments) (failure : Failure) : Completion :=
  ⟨s.log a,some failure⟩

def runBody (s : Snapshot) : Body → Completion
  | [] => s.finish
  | .append text :: rest => runBody (s.append text) rest
  | .invoke args :: rest =>
    match s.cells.guardWrite with
    | none => runBody (s.store args) rest
    | some f => s.interrupt args f

inductive Evaluate : Snapshot → Body → Completion → Prop where
  | done (s : Snapshot) : Evaluate s [] s.finish
  | append {s : Snapshot} {text xs r} : Evaluate (s.append text) xs r →
      Evaluate s (.append text::xs) r
  | provided {s : Snapshot} {a xs r} : s.cells.vacant = true →
      Evaluate (s.store a) xs r → Evaluate s (.invoke a::xs) r
  | early {s : Snapshot} {f} (a : Arguments) (rest : Body) :
      s.cells.guardWrite = some f → Evaluate s (.invoke a::rest) (s.interrupt a f)

theorem runBody_evaluates (s : Snapshot) (code : Body) : Evaluate s code (runBody s code) := by
  induction code generalizing s with
  | nil => exact .done s
  | cons op rest ih =>
    cases op with
    | append text => exact .append (ih _)
    | invoke a =>
      rw [runBody]
      cases e : s.cells.guardWrite with
      | none => exact .provided (s.cells.writable.mp e) (ih _)
      | some f => exact .early a rest e

theorem Evaluate.exec {s : Snapshot} {xs : Body} {r : Completion}
    (run : Evaluate s xs r) : runBody s xs = r := by
  induction run with
  | done => rfl
  | append _ ih => exact ih
  | @provided s _ _ _ empty _ ih =>
    rw [runBody,s.cells.writable.mpr empty]
    exact ih
  | early _ _ h =>
    rw [runBody,h]

theorem runBody_iff (s : Snapshot) (xs : Body) (r : Completion) :
    runBody s xs = r ↔ Evaluate s xs r := by
  constructor
  · rintro rfl
    exact runBody_evaluates _ _
  · exact Evaluate.exec

end JsProof.Test262.PromiseExecutor
