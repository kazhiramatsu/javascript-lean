import Test262StringPatternDirectCall

/-! Strict comparisons use the ECMAScript Number and primitive
equality operations. Abstract equality here requires the two operands
to be Numbers, where IsLooselyEqual invokes IsStrictlyEqual. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringPatternDirect
open Objects
open Values (Text Datum)
open StringScripts (World)
open StringPatternPair (Argument)
open StringPattern (Method)
open StringPatternObject (Projection project Observed)
open TopLevel (Env varProperty)
open RegExpIterator (globalId)

def projectResult : Method → Projection
  | .search => .result
  | .matching => .field (.slot 0)

structure Test where
  invocation : Invocation
  strict : Bool
  expected : Datum
  deriving Lean.ToExpr

def equal (strict : Bool) (x : Objects.Value) (d : Datum) : Bool :=
  if strict then ArraySearch.equal .indexOf x (.primitive d)
  else match x,d with
    | .primitive (.number a),.number b => a.strictEqual b
    | _,_ => false

inductive Equal : Bool → Objects.Value → Datum → Prop where
  | strict : ArraySearch.equal .indexOf x (.primitive d) = true → Equal true x d
  | numbers {a b : Values.Number} : a.strictEqual b = true → Equal false (.primitive (.number a)) (.number b)

theorem equal_ok (ok : equal strict x d = true) : Equal strict x d := by
  cases strict with
  | true => exact .strict ok
  | false =>
    cases x with
    | primitive value =>
      cases value <;> cases d <;> first | exact .numbers ok | cases ok
    | _ => cases ok

def step (h : World) (v : Objects.Value) (r : Test) : Option World := do
  let (x,t) ← call h v r.invocation
  let y ← project (projectResult r.invocation.method) (.normal x,t)
  guard (equal r.strict y r.expected)
  return t

def Stepped (h : World) (v : Objects.Value) (r : Test) (t : World) :=
  ∃ x y, Called h v r.invocation x t ∧
    Observed (projectResult r.invocation.method) (.normal x,t) y ∧ Equal r.strict y r.expected

theorem stepped (ok : step h v r = some t) : Stepped h v r t := by
  obtain ⟨⟨x,u⟩,ran,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨y,got,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,yes,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨x,y,called ran,StringPatternObject.observed got,equal_ok (GeneratorMeta.guarded yes)⟩

/- Script var runs beside the projected intrinsic heap. No closed
operation in this source grammar observes the variable's own name. -/
def available (h : World) (name : String) : Bool :=
  match h.node globalId with
  | some o => decide (o.own (PrimitiveHome.key name) = none ∧ o.extensible = true)
  | none => false

def Stored (h : World) (name : String) (v : Objects.Value) :=
  let k := PrimitiveHome.key name
  ∃ o, h.node globalId = some o ∧
    ∀ strict, ∃ start finish : Env,
      (Env.mk o []).declare (.script strict) k .variable = some start ∧
      start.read (.script strict) k = some .undef ∧
      start.assign (.script strict) k v = some finish ∧
      finish.read (.script strict) k = some v ∧
      finish.target.own k = some (varProperty v) ∧
      ∀ other, other ≠ k → finish.target.own other = o.own other

theorem stored (ok : available h name = true) (v : Objects.Value) : Stored h name v := by
  unfold available at ok
  split at ok
  next o node =>
    obtain ⟨missing,free⟩ := of_decide_eq_true ok
    refine ⟨o,node,fun strict => ?_⟩
    obtain ⟨start,finish,declare,old,_,put,read,slot,_,rest⟩ :=
      TopLevel.script_shadow (env := ⟨o,[]⟩) rfl missing free strict v
    exact ⟨start,finish,declare,old,put,read,slot,rest⟩
  next => cases ok

end JsProof.Test262.StringPatternDirect
