import Test262ArgumentDefaultsEffects

/-!
ES2025 §§10.2.11, 15.5.2 and 27.5. Parameter initialization occurs at
the call. The generator variant has a suspended-start boundary even
though its body contains no yield. One next resumes exactly that frame.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArgumentDefaults
open Values Objects

def Formal.safe (f : Formal) : Bool :=
  match f.init with
  | some (.argument (.index i)) => decide (i < 8)
  | _ => true

def Program.safe (p : Program) : Bool := p.params.all Formal.safe

theorem all_safe {ps : List Formal} {f : Formal} (ok : ps.all Formal.safe = true)
    (mem : f ∈ ps) : f.safe = true := by
  induction ps with
  | nil => cases mem
  | cons a rest ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    cases mem with
    | head => exact ok.1
    | tail _ tail => exact ih ok.2 tail

theorem Entered.default_get {p m} (entry : Entered p m) (ok : p.safe = true)
    {x k} (declared : Formal.mk x (some (.argument k)) ∈ p.params)
    (call : Calls DescriptorScripts.State) :
    Get call m.heap m.id k.key (.object m.id) 2
      (.normal ((Formal.mk x (some (.argument k))).resolve p.values .undef),m.heap) := by
  rw [reads_actual]
  apply entry.get
  have valid := all_safe ok declared
  cases k with
  | size => exact True.intro
  | index i => change i < 8; exact of_decide_eq_true valid

inductive Launch where
  | immediate (m : Frame)
  | suspended (m : Frame)

def Program.launch (p : Program) : Option Launch := do
  let m ← p.beginCall
  return if p.target.deferred then .suspended m else .immediate m

def deliver : Launch → Bool → Option Frame
  | .immediate m,false => some m
  | .suspended m,true => some m
  | _,_ => none

inductive Started (p : Program) : Launch → Prop where
  | immediate : Entered p m → p.target.deferred = false → Started p (.immediate m)
  | suspended : Entered p m → p.target.deferred = true → Started p (.suspended m)

theorem started {p l} (ok : Program.launch p = some l) : Started p l := by
  rw [Program.launch] at ok
  obtain ⟨m,entry,ok⟩ := Defaults.splitBind ok
  cases ok
  cases defer : p.target.deferred with
  | true => exact .suspended (entered entry) defer
  | false => exact .immediate (entered entry) defer

theorem Started.delivered {p l m} (start : Started p l) (go : deliver l p.resume = some m) :
    Entered p m ∧ p.resume = p.target.deferred := by
  cases start with
  | immediate entered ready =>
    cases next : p.resume <;> rw [next] at go
    · cases go; exact ⟨entered,ready.symm⟩
    · cases go
  | suspended entered wait =>
    cases next : p.resume <;> rw [next] at go
    · cases go
    · cases go; exact ⟨entered,wait.symm⟩

theorem no_early_body (m : Frame) :
    deliver (.suspended m) false = none ∧ deliver (.suspended m) true = some m :=
  ⟨rfl,rfl⟩

-- The supported increment has an exact precondition: the outer variable
-- is still +0, and the only addend is the Number literal 1.
def Program.bump (p : Program) : DescriptorScripts.Statement :=
  .assign p.counter (right (.whole false (0 + 1)))

def Program.post (p : Program) : DescriptorScripts.Statement :=
  .same false (.name p.counter) (right (.whole false p.expectedCount))

structure Report where
  entry : Frame
  body : Frame
  bumped : Frame
  final : Frame

def Program.run (p : Program) (strict : Bool) : Option Report := do
  let launch ← p.launch
  let entry ← deliver launch p.resume
  let mode := p.target.bodyStrict strict
  let body ← execute mode entry p.body
  guard (DescriptorScripts.lookup body.heap p.counter = some (number 0))
  let bumped ← ArgumentScripts.advance mode false body p.bump
  let final ← ArgumentScripts.advance strict false bumped p.post
  return ⟨entry,body,bumped,final⟩

structure Completed (p : Program) (strict : Bool) (r : Report) : Prop where
  start : ∃ l, Started p l ∧ deliver l p.resume = some r.entry
  body : Steps (p.target.bodyStrict strict) r.entry p.body r.body
  zero : DescriptorScripts.lookup r.body.heap p.counter = some (number 0)
  bump : ArgumentScripts.Transition (p.target.bodyStrict strict) false r.body p.bump r.bumped
  post : ArgumentScripts.Transition strict false r.bumped p.post r.final

theorem completed {p strict r} (ok : Program.run p strict = some r) : Completed p strict r := by
  rw [Program.run] at ok
  obtain ⟨l,start,ok⟩ := Defaults.splitBind ok
  obtain ⟨entry,delivered,ok⟩ := Defaults.splitBind ok
  obtain ⟨body,ran,ok⟩ := Defaults.splitBind ok
  obtain ⟨_,zero,ok⟩ := Defaults.splitBind ok
  obtain ⟨bumped,bump,ok⟩ := Defaults.splitBind ok
  obtain ⟨final,post,ok⟩ := Defaults.splitBind ok
  cases ok
  exact ⟨⟨l,started start,delivered⟩,executed ran,allowed zero,ArgumentScripts.advance_iff.mp bump,
    ArgumentScripts.advance_iff.mp post⟩
end JsProof.Test262.ArgumentDefaults
