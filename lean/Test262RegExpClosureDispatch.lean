import Test262RegExpClosureObject

/-! Ordinary accessor calls and dynamic exec calls share closures,
captured bindings and the receiver. The total getter/setter interface
uses a distinguished thrown undefined for an unmodeled callback. No
admitted assertion can accept that sentinel. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpClosures
open Objects
open StringScripts (World State)
open RegExpProtocol (Expected inspect)
open StringMatchIterator (builtinExec)

def invoke (x : Frame) (i : ObjectId) (a : Activation) (h : World) : Option Reply := do
  let body ← x.method i
  execute a body.result h body.actions

def Invoked (x : Frame) (i : ObjectId) (a : Activation) (h : World) (out : Reply) :=
  ∃ body, x.method i = some body ∧ Executed a body.result h body.actions out

theorem invoked (ok : invoke x i a h = some out) : Invoked x i a h out := by
  obtain ⟨body,found,ran⟩ := Assign.bind_some_iff.mp ok
  exact ⟨body,found,executed ran⟩

def unsupported (h : World) : Reply := (.throwValue .undef,h)

theorem no_sentinel (p : Expected) (h : World) : inspect p (unsupported h) = none := by
  cases p <;> rfl

def access (x : Frame) : Calls State := fun i self args h =>
  (invoke x i ⟨self,args⟩ h).getD (unsupported h)

theorem accessed (ok : access x i receiver args h = out) (valid : out ≠ unsupported h) :
    Invoked x i ⟨receiver,args⟩ h out := by
  rw [access] at ok
  cases hit : invoke x i ⟨receiver,args⟩ h with
  | none =>
    rw [hit] at ok
    exact False.elim (valid ok.symm)
  | some r =>
    rw [hit] at ok
    cases ok;exact invoked hit

def callable (x : Frame) (h : World) : Objects.Value → Bool
  | .object i => (x.method i).isSome || StringScripts.callable h (.object i)
  | _ => false

def call (x : Frame) (h : World) (f self : Objects.Value) (args : List Objects.Value) :
    Option Reply := do
  let .object i := f | none
  if (x.method i).isSome then invoke x i ⟨self,args⟩ h
  else StringCalls.call h f self args

theorem called (found : x.method i = some b)
    (ok : call x h (.object i) self args = some out) :
    Executed ⟨self,args⟩ b.result h b.actions out := by
  change (if (x.method i).isSome then invoke x i ⟨self,args⟩ h else _) = _ at ok
  rw [found] at ok
  have hit : invoke x i ⟨self,args⟩ h = some out := ok
  obtain ⟨body,other,proof⟩ := invoked hit
  cases Option.some.inj (found.symm.trans other)
  exact proof

def slots (x : Frame) : RegExpCore.Slots := fun i => (x.pattern i).map RegExpSyntax.Literal.code

def core (x : Frame) : RegExpUnit.Ops State :=
  {RegExpSteps.ops with
    getter := access x
    setter := access x
    strings.conversion.callable := callable x
    strings.conversion.call := call x}

def ops (x : Frame) := RegExpCore.dispatch (core x) (slots x) builtinExec

theorem dynamic (found : x.method i = some b) (distinct : i ≠ builtinExec)
    (ok : RegExpExec.call (ops x) r s (.object i) h = some out) :
    Executed ⟨.object r,[.primitive (.text s)]⟩ b.result h b.actions out := by
  have different : Objects.Value.object i ≠ .object builtinExec :=
    fun eq => distinct (Objects.Value.object.inj eq)
  change RegExpCore.invoke (core x) (slots x) builtinExec h (.object i)
    (.object r) [.primitive (.text s)] = some out at ok
  rw [RegExpCore.invoke,ite_eq_right different] at ok
  exact called found ok

end JsProof.Test262.RegExpClosures
