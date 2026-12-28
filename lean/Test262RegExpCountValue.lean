import Test262RegExpCursor
import Test262RegExpMatchSnapshot

/-! An own valueOf method increments a counter and returns a literal
or a captured primitive. State is threaded through assignments and the
lastIndex coercion. The next assertion can observe object identity. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCount
open Objects
open Values (Text Datum)
open RegExpExec (lastKey)
open StringScripts (World getter)
open RegExpCursor (Context Invoked Observed)
open RegExpMatchReject (put written)
open RegExpMatchSnapshot (committed)
open RegExpExecArguments (Saw saw counted)

def reset (h : World) (name : String) : World :=
  {h with extra := {h.extra with ticks := [], locals := [⟨name,.primitive (.number .posZero),true⟩]}}

theorem starts (h : World) (name : String) :
    (reset h name).extra.count name = 0 ∧
    (reset h name).extra.locals = [⟨name,.primitive (.number .posZero),true⟩] := ⟨rfl,rfl⟩

def body (name : String) (d : Datum) : StringScripts.Body :=
  ⟨some name,.give (.atom (.datum d))⟩

def hold (h : World) (name : String) (d : Datum) :=
  RegExpMatch.fields h [(Conversion.valueOfKey,.method (body name d))]

theorem counted_body (ok : StringScripts.invoke (body name d) h = some (answer,t)) :
    answer = .normal (.primitive d) ∧ t.nodes = h.nodes ∧ t.extra.ticks = name :: h.extra.ticks := by
  obtain ⟨u,inc,rest⟩ := Assign.bind_some_iff.mp ok
  have hit := StringScripts.incremented inc
  change some (Objects.Completion.normal (Objects.Value.primitive d),u) = some (answer,t) at rest
  cases rest
  exact ⟨rfl,hit.2,hit.1⟩

inductive Last where
  | identity
  | offset (d : Datum)
  deriving Lean.ToExpr

structure Row where
  input : Text
  result : RegExpCursor.Expected
  last : Last
  calls : Datum
  deriving Lean.ToExpr

def checkLast (h : World) (i object : ObjectId) : Last → Bool
  | .identity => RegExpMatch.Lookup.check ⟨i,lastKey,.object object⟩ h
  | .offset d => RegExpExecArguments.read h i lastKey d

def LastSeen (h : World) (i object : ObjectId) : Last → Prop
  | .identity => Get getter h i lastKey (.object i) 3 (.normal (.object object),h)
  | .offset d => Saw h i lastKey d

theorem seen (ok : checkLast h i object last = true) : LastSeen h i object last := by
  cases last with
  | identity => exact RegExpMatch.Lookup.read (x:=⟨i,lastKey,.object object⟩) ok
  | offset => exact saw ok

def observe (h : World) (i object : ObjectId) (name : String) (r : Row)
    (result : Objects.Completion Objects.Value) :=
  (RegExpCursor.inspect i h result r.result && checkLast h i object r.last) && counted h name r.calls

def Checked (h : World) (i object : ObjectId) (name : String) (r : Row)
    (result : Objects.Completion Objects.Value) :=
  Observed i h result r.result ∧ LastSeen h i object r.last ∧
    ∃ d, h.extra.read name = some (.primitive d) ∧ Harness.same d r.calls = true

theorem checked (ok : observe h i object name r result = true) :
    Checked h i object name r result := by
  obtain ⟨first,count⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ans,kept⟩ := Bool.and_eq_true_iff.mp first
  refine ⟨RegExpCursor.observed ans,seen kept,?_⟩
  unfold counted at count
  cases hit : h.extra.read name with
  | none => rw [hit] at count;cases count
  | some v =>
    rw [hit] at count
    cases v with
    | primitive d => exact ⟨d,rfl,count⟩
    | object | symbol => cases count

def step (c : Context) (h : World) (name : String) (object : ObjectId)
    (clear : Bool) (r : Row) : Option World := do
  let t ← put h c.id lastKey (.object object)
  let u := if clear then reset t name else t
  let (result,w) ← RegExpCursor.invoke c .exec u (RegExpCursor.argument r.input)
  if observe w c.id object name r result then some w else none

def Ran (c : Context) (h : World) (name : String) (object : ObjectId)
    (clear : Bool) (r : Row) (w : World) :=
  ∃ t result, Objects.Set getter h c.id lastKey (.object object) (.object c.id) 3 (.normal true,t) ∧
    Get getter t c.id lastKey (.object c.id) 3 (.normal (.object object),t) ∧
    Invoked c .exec (if clear then reset t name else t) (RegExpCursor.argument r.input) (result,w) ∧
    Checked w c.id object name r result

theorem ran (ok : step c h name object clear r = some w) : Ran c h name object clear r w := by
  obtain ⟨t,write,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨result,z⟩,call,done⟩ := Assign.bind_some_iff.mp rest
  dsimp only at done
  split at done
  next yes =>
    cases done
    exact ⟨t,result,written write,get_iff.mpr ((committed write).read_back getter _ 2),
      RegExpCursor.invoked call,checked yes⟩
  next => cases done

end JsProof.Test262.RegExpCount
