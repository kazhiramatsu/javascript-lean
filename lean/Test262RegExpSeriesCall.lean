import Test262RegExpSeriesInit

/-! The dynamic method receives its matcher and the converted subject.
The result branch uses exact mutable bindings. The callback budget
tracks the size of the source dispatch rather than the input length. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSeries
open Objects
open Values (Text)
open StringScripts (World State)
open RegExpClosures (Reply)

def execute (c : Context) (h : World) :=
  match c.rule with
  | .branches cases => counted c.name cases h
  | .once pre i => once c.rx c.name i pre h

def Executed (c : Context) (h : World) (out : Reply) :=
  match c.rule with
  | .branches cases => Counted c.name cases h out
  | .once pre i => Replied c.rx c.name i pre h out

theorem executed (ok : execute c h = some out) : Executed c h out := by
  unfold execute at ok
  unfold Executed
  cases selected : c.rule with
  | branches cases => rw [selected] at ok;exact branched ok
  | once pre i => rw [selected] at ok;exact replied ok

def base (c : Context) := RegExpMatches.ops (some c.source) c.methods

def call (c : Context) (h : World) (fn self : Objects.Value) (args : List Objects.Value) :=
  if fn = .object c.fn then
    match args with
    | [.primitive (.text _)] => if self = .object c.rx then execute c h else none
    | _ => none
  else (base c).exec.strings.conversion.call h fn self args

def budget : Rule → Nat
  | .branches cases => cases.length + 1
  | .once .. => 2

def ops (c : Context) : Objects.RegExpMatches.Ops State :=
  {base c with
    exec.strings.conversion.callable := fun h v => decide (v = .object c.fn) ||
      (base c).exec.strings.conversion.callable h v
    exec.strings.conversion.call := call c
    budget := fun _ => budget c.rule}

theorem calls (c : Context) (h : World) (s : Text) :
    (ops c).exec.strings.conversion.callable h (.object c.fn) = true ∧
    RegExpExec.call (ops c).exec c.rx s (.object c.fn) h = execute c h := by
  constructor
  · change (decide (Objects.Value.object c.fn = .object c.fn) || _) = true
    rw [decide_eq_true rfl];rfl
  · change call c h (.object c.fn) (.object c.rx) [.primitive (.text s)] = _
    unfold call
    rw [ite_eq_left rfl]
    exact ite_eq_left rfl

theorem callback {c : Context}
    (done : RegExpExec.call (ops c).exec c.rx s (.object c.fn) h = some out) :
    Executed c h out := executed ((calls c h s).2.symm.trans done)

end JsProof.Test262.RegExpSeries
