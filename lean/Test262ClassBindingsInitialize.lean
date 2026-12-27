import Test262ClassBindingsBlock

/-!
Static fields and static blocks run in source order. A private value
appears only at its declaration. The class holder receives the constructor
only after every initializer completed normally.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassBindings
open Values Objects

def State.store (s : State) (k : String) (v : V) : State :=
  {s with fields := (k,v) :: s.fields}

def State.addPrivate (s : State) (k : String) (v : Datum) : State :=
  {s with secrets := (k,v) :: s.secrets}

def assignField (s : State) (v : V) : Option String → Option State
  | none => some s
  | some name => write s none name v

def Element.run (d : Definition) (s : State) : Element → Option Boundary
  | .method .. => some (.normal s)
  | .block b => commands d b.localBinding s b.code
  | .field k dest e => do
    let v ← e.eval d s none
    let t ← assignField s v dest
    return .normal (t.store k v)
  | .hidden k v => some (.normal (s.addPrivate k v))

inductive Initialized (d : Definition) (s : State) : Element → Boundary → Prop where
  | method : Initialized d s (.method name probe) (.normal s)
  | block {b : Block} : Trace d b.localBinding s b.code stop → Initialized d s (.block b) stop
  | field : Expr.eval d s none e = some v → assignField s v dest = some t →
      Initialized d s (.field k dest e) (.normal (t.store k v))
  | hidden : Initialized d s (.hidden k v) (.normal (s.addPrivate k v))

theorem initialized {m : Element} {d s result} (ok : m.run d s = some result) :
    Initialized d s m result := by
  cases m with
  | method => cases ok; exact .method
  | block => exact .block (commands_iff.mp ok)
  | hidden => cases ok; exact .hidden
  | field =>
    rw [Element.run] at ok
    obtain ⟨v,seen,ok⟩ := Defaults.splitBind ok
    obtain ⟨t,wrote,ok⟩ := Defaults.splitBind ok
    cases ok
    exact .field seen wrote

def elements (d : Definition) (s : State) : List Element → Option Boundary
  | [] => some (.normal s)
  | m::ms => do
    match ← m.run d s with
    | .normal t => elements d t ms
    | .thrown t => return .thrown t

inductive Sequence (d : Definition) : State → List Element → Boundary → Prop where
  | done : Sequence d s [] (.normal s)
  | next : Initialized d s m (.normal t) → Sequence d t ms result → Sequence d s (m::ms) result
  | stop : Initialized d s m (.thrown t) → Sequence d s (m::ms) (.thrown t)

theorem sequence {d s ms result} (ok : elements d s ms = some result) :
    Sequence d s ms result := by
  induction ms generalizing s with
  | nil => cases ok; exact .done
  | cons m ms ih =>
    rw [elements] at ok
    obtain ⟨b,step,ok⟩ := Defaults.splitBind ok
    cases b with
    | normal t => exact .next (initialized step) (ih ok)
    | thrown t => cases ok; exact .stop (initialized step)

theorem stop_all (d : Definition) {s l x} (seen : blockRead s l x = some .errorObject)
    (rest : List Command) (ms : List Element) :
    elements d s (.block ⟨l,.raise x :: rest⟩ :: ms) = some (.thrown s) := by
  have halted : Element.run d s (.block ⟨l,.raise x :: rest⟩) = some (.thrown s) :=
    thrown_suffix d seen rest
  rw [elements,halted]
  rfl

def Definition.complete (d : Definition) : Boundary → Option State
  | .normal s => if d.rescue.isSome then some s else some (s.put d.form.holder .constructor)
  | .thrown s => do
    let rescue ← d.rescue
    s.bind rescue.dest .errorObject

inductive Completed (d : Definition) : Boundary → State → Prop where
  | published : d.rescue = none → Completed d (.normal s) (s.put d.form.holder .constructor)
  | localClass : d.rescue = some rescue → Completed d (.normal s) s
  | caught : d.rescue = some rescue → s.bind rescue.dest .errorObject = some t →
      Completed d (.thrown s) t

theorem completed {d : Definition} {b s} (ok : d.complete b = some s) :
    Completed d b s := by
  cases b with
  | normal t =>
    rw [Definition.complete] at ok
    cases found : d.rescue with
    | none => rw [found] at ok; cases ok; exact .published found
    | some rescue => rw [found] at ok; cases ok; exact .localClass found
  | thrown t =>
    rw [Definition.complete] at ok
    obtain ⟨rescue,found,ok⟩ := Defaults.splitBind ok
    exact .caught found ok

theorem caught_identity {d s t} (ok : Completed d (.thrown s) t) :
    ∃ rescue, d.rescue = some rescue ∧ t.outside rescue.dest = some .errorObject ∧
      ∀ x, x ≠ rescue.dest → t.outside x = s.outside x := by
  cases ok with
  | caught found write =>
    obtain ⟨_,_,rfl,stored⟩ := bound write
    exact ⟨_,found,stored,fun _ away => s.there away _⟩
end JsProof.Test262.ClassBindings
