import Test262RegExpCursorRealm
import Test262RegExpExecArgumentsObserve

/-! Explicit setup, one ordinary call and observations of its completion
or post-state. A non-writable lastIndex is supplied as a partial data
descriptor, leaving its value and other attributes unchanged. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCursor
open Objects
open Values (Datum Text)
open StringScripts (World State)
open RegExpExec (lastKey)
open RegExpMatchReject (put written)
open RegExpExecArguments (read Saw saw)

inductive Setup where
  | clean
  | given (value : Datum)
  | lock
  deriving Lean.ToExpr

inductive Expected where
  | value (answer : Datum)
  | offset (answer : Datum)
  | array (length item : Datum)
  | typeError
  deriving Lean.ToExpr

structure Program where
  source : RegExpSyntax.Literal
  setup : Setup
  method : Method
  input : Text
  expected : Expected
  deriving Lean.ToExpr

def writable (h : World) :=
  RegExpMatch.fields h [(PrimitiveHome.key "writable",.datum (.flag false))]

def lock (h : World) (i : ObjectId) : Option World := do
  let (descriptor,t) ← writable h
  let (.normal (.object j),u) ← Properties.defineProperty .object (StringFlags.hooks {})
    t 3 (.object i) lastKey (.object descriptor) | none
  if i = j then some u else none

def Locked (h : World) (i : ObjectId) (u : World) :=
  ∃ descriptor t, writable h = some (descriptor,t) ∧
    Properties.defineProperty .object (StringFlags.hooks {})
      t 3 (.object i) lastKey (.object descriptor) = some (.normal (.object i),u)

theorem locked (ok : lock h i = some u) : Locked h i u := by
  unfold lock at ok
  cases made : writable h with
  | none => rw [made] at ok;cases ok
  | some desc =>
    obtain ⟨d,t⟩ := desc
    rw [made] at ok
    dsimp only [Bind.bind,Option.bind] at ok
    cases hit : Properties.defineProperty .object (StringFlags.hooks {})
        t 3 (.object i) lastKey (.object d) with
    | none => rw [hit] at ok;cases ok
    | some out =>
      obtain ⟨c,w⟩ := out
      rw [hit] at ok
      cases c with
      | typeError | throwValue => cases ok
      | normal v =>
        cases v with
        | primitive | symbol => cases ok
        | object j =>
          change (if i = j then some w else none) = some u at ok
          split at ok
          next same => subst j;cases ok;exact ⟨d,t,made,hit⟩
          next => cases ok

def prepare (h : World) (i : ObjectId) : Setup → Option World
  | .clean => some h
  | .given d => put h i lastKey (.primitive d)
  | .lock => lock h i

def Prepared (h : World) (i : ObjectId) (op : Setup) (t : World) :=
  match op with
  | .clean => h = t
  | .given d => Objects.Set StringScripts.getter h i lastKey (.primitive d)
      (.object i) 3 (.normal true,t)
  | .lock => Locked h i t

theorem prepared (ok : prepare h i op = some t) : Prepared h i op t := by
  cases op with
  | clean => exact Option.some.inj ok
  | given => exact written ok
  | lock => exact locked ok

def inspect (i : ObjectId) (h : World) : Objects.Completion Objects.Value → Expected → Bool
  | .typeError,.typeError => true
  | .normal (.primitive d),.value want => Harness.same d want
  | .normal _,.offset want => read h i lastKey want
  | .normal (.object a),.array len item =>
    read h a Assign.lengthKey len && read h a RegExpExec.zeroKey item
  | _,_ => false

inductive Observed (i : ObjectId) (h : World) :
    Objects.Completion Objects.Value → Expected → Prop where
  | typeError : Observed i h .typeError .typeError
  | value : Harness.same d want = true → Observed i h (.normal (.primitive d)) (.value want)
  | offset : Saw h i lastKey want → Observed i h (.normal v) (.offset want)
  | array : Saw h a Assign.lengthKey len → Saw h a RegExpExec.zeroKey item →
      Observed i h (.normal (.object a)) (.array len item)

theorem observed (ok : inspect i h result expected = true) :
    Observed i h result expected := by
  unfold inspect at ok
  split at ok
  · exact .typeError
  · exact .value ok
  · exact .offset (saw ok)
  · obtain ⟨len,item⟩ := Bool.and_eq_true_iff.mp ok
    exact .array (saw len) (saw item)
  · cases ok

def execute (c : Context) (h : World) (p : Program) : Option World := do
  let u ← prepare h c.id p.setup
  let (result,t) ← invoke c p.method u (argument p.input)
  if inspect c.id t result p.expected then some t else none

def Checked (c : Context) (h : World) (p : Program) (t : World) :=
  ∃ u result, Prepared h c.id p.setup u ∧
    Invoked c p.method u (argument p.input) (result,t) ∧ Observed c.id t result p.expected

theorem checked (ok : execute c h p = some t) : Checked c h p t := by
  obtain ⟨u,setup,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨v,w⟩,run,done⟩ := Assign.bind_some_iff.mp rest
  dsimp only at done
  split at done
  next yes => cases done;exact ⟨u,v,prepared setup,invoked run,observed yes⟩
  next => cases done

def check (p : Program) := let (c,h) := create p.source initial; (execute c h p).isSome

def Verified (p : Program) := let (c,h) := create p.source initial; ∃ t, Checked c h p t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  unfold Verified
  cases entry : create p.source initial with
  | mk c h =>
    rw [entry] at ok
    dsimp only at ok
    cases hit : execute c h p with
    | none => rw [hit] at ok;cases ok
    | some t => exact ⟨t,checked hit⟩

end JsProof.Test262.RegExpCursor
