import Test262CallTargetState

/-!
The same frame recorder is used after an ordinary call, argument forwarding, accessor get and a template tag call. The receiver is explicit for call, apply and the getter. Reflect.apply supplies an object and an actual empty array read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallTarget
open JsProof.Objects
open GeneratorMeta (V key num unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken)
open FunctionNew (ordinary deny)
open TopLevel (varProperty)
open AsyncActivation (Receiver bindThis)
open FunctionDispatch (Request)


def ops : ArraySearch.Ops Unit :=
  ArraySearch.ordinary deny (fun _ _ => none) fun h v =>
    match v with
    | .primitive (.number n) => some (.normal (ArraySearch.truncate n),h)
    | _ => none

def readArgs := FunctionDispatch.Effects.provide ops 0
def enabled (_ : Store) (i : ObjectId) := decide (i = 7)

def invoke (strict : Bool) : FunctionDispatch.Invoke Unit := fun h f v args =>
  match v with
  | .primitive .undef => save null (call global strict f .absent args) h
  | .object i => save null (call global strict f (.explicit i) args) h
  | _ => none

def bare (strict : Bool) (h : Store) (args : List V) (t : Store) :=
  invoke strict h 7 .undef args = some (.normal .undef,t) ∧
  Recorded strict null (call global strict 7 .absent args) h t

theorem direct (strict : Bool) : bare strict (ready null) [] (ready .undef) :=
  ⟨rfl,recorded strict rfl⟩

def explicit (reflect : Bool) (v : V) :=
  let h := ((ready v).allocate root).2
  if reflect then (h.allocate empty).2 else h

inductive Forward where
  | apply | send | reflect
  deriving Repr, Lean.ToExpr

def Forward.reflects : Forward → Bool
  | .reflect => true
  | _ => false

def Forward.request : Forward → Request
  | .apply => .apply .undef
  | .send => .call []
  | .reflect => .apply (.object 9)

def Forwarded (strict : Bool) (m : Forward) :=
  let h := explicit m.reflects null
  let t := explicit m.reflects .undef
  let v := Objects.Value.object 8
  h.node 8 = some root ∧
  (if m.reflects then FunctionDispatch.Effects.Collected ops h 9 0 [] h else True) ∧
  FunctionDispatch.run enabled readArgs (invoke strict) h v m.request (.object 7) =
    some (.normal .undef,t) ∧
  FunctionDispatch.Forwarded readArgs (invoke strict) h 7 v m.request (.normal .undef,t) ∧
  Recorded strict null (call global strict 7 (.explicit 8) []) h t

theorem forwarded (strict : Bool) (m : Forward) : Forwarded strict m := by
  cases m with
  | reflect =>
    exact ⟨rfl,FunctionDispatch.Effects.collected_iff.mp rfl,rfl,
      FunctionDispatch.forward_iff.mp rfl,recorded _ rfl⟩
  | send | apply =>
    exact ⟨rfl,True.intro,rfl,FunctionDispatch.forward_iff.mp rfl,recorded _ rfl⟩

def getters (strict : Bool) : Calls Unit := fun i receiver args h =>
  match invoke strict h i receiver args with
  | none => (.typeError,h)
  | some out => out

def Property (strict : Bool) :=
  Literal strict ∧
  Get (getters strict) (memberState null) 6 m (.object 6) 8 (.normal .undef,memberState .undef) ∧
  invoke strict (memberState null) 7 (.object 6) [] = some (.normal .undef,memberState .undef) ∧
  Recorded strict null (call global strict 7 (.explicit 6) []) (memberState null) (memberState .undef)

theorem property (strict : Bool) : Property strict :=
  ⟨literal strict,get_iff.mpr rfl,rfl,recorded _ rfl⟩

def pieces : TemplateValues.Template.Parts := [.empty]
def tag (v : V) := (TemplateValues.Template.allocate 5 pieces (ready v)).2

def Tagged (strict : Bool) :=
  (ready null).node 8 = none ∧ (ready null).node 9 = none ∧
  TemplateValues.Template.Live (tag null) 5 8 pieces ∧
  Objects.Integrity.Holds .frozen (TemplateValues.Template.cooked 5 pieces 9) ∧
  Objects.Integrity.Holds .frozen (TemplateValues.Template.raw 5 pieces) ∧
  bare strict (tag null) [.object 8] (tag .undef) ∧
  TemplateValues.Template.Live (tag .undef) 5 8 pieces

theorem tagged (strict : Bool) : Tagged strict :=
  ⟨rfl,rfl,⟨rfl,rfl⟩,(TemplateValues.Template.frozen 5 pieces 9).1,
   (TemplateValues.Template.frozen 5 pieces 9).2,⟨rfl,recorded _ rfl⟩,rfl,rfl⟩

end JsProof.Test262.CallTarget
