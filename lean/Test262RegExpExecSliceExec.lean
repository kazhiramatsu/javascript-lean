import Test262RegExpExecSliceEntry

/-! Read exec from the actual receiver and perform the ordinary
ToString conversion before selection in the corresponding alphabet.
The local result is immutable and absent at declaration time. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.RegExpExecSlice
open Objects
open StringScripts (World)
open Values (Text Datum)
open RegExpBorrowedText (Header Literal Call)
open RegExpSteps (ops)
open RegExpCursor (Method)
open RegExpMatch (Lookup)
open TopLevel (Env)
open PrimitiveHome (key)
open StringScripts (State)

def invoke (x : Call) (arg : Objects.Value) (h : World) :=
  if x.full then RegExpUnicode.exec ops x.context.slots h x.self arg
  else RegExpCore.exec ops x.context.slots h x.self arg

def Invoked (x : Call) (arg : Objects.Value) (h : World)
    (out : Outcome State RegExpCore.AnswerId) :=
  Outcome.Follows (Strings.Coerced ops.strings h arg .string ops.strings.codec.asText)
    (fun text t => if x.full then
      RegExpUnicode.Executed .ecma2025 ops x.context.code t x.context.id text
    else RegExpCore.Executed ops x.context.code t x.context.id text) out

theorem invoke_iff : invoke x arg h = some out ↔ Invoked x arg h out := by
  unfold invoke Invoked
  cases x.full
  · exact RegExpCore.exec_iff x.context.branded
  · exact RegExpUnicode.exec_iff x.context.branded

def LocalResult (label : String) (v : Objects.Value) :=
  ∀ strict, ∃ a b, (Env.mk {} []).declare (.script strict) (key label) .constant = some a ∧
    a.read (.script strict) (key label) = none ∧ a.initialize (key label) v = some b ∧
    b.read (.script strict) (key label) = some v

theorem bound (label : String) (v : Objects.Value) : LocalResult label v := by
  intro strict
  exact ⟨_,_,rfl,TopLevel.read_head _ _ _ _,TopLevel.initialize_head _ _ _ _,
    TopLevel.read_head _ _ _ _⟩

def execute (f : Header) (r : Literal) (h : World) : Option (RegExpCore.AnswerId × World) := do
  let (x,t) ← prepare f h r
  guard ((Method.exec.lookup x.context.id).check t)
  let (.normal a,u) ← invoke x f.input t | none
  return (a,u)

def Executed (f : Header) (r : Literal) (h : World) (a : RegExpCore.AnswerId) (u : World) :=
  ∃ x t, Prepared f h r x t ∧ (Method.exec.lookup x.context.id).Read t ∧
    Invoked x f.input t (.normal a,u)

theorem executed (ok : execute f r h = some (a,u)) : Executed f r h a u := by
  obtain ⟨⟨x,t⟩,enter,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,get,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨result,v⟩,hit,done⟩ := Assign.bind_some_iff.mp rest
  cases result with
  | normal => cases done;exact ⟨x,t,prepared enter,Lookup.read (GeneratorMeta.guarded get),
      invoke_iff.mp hit⟩
  | _ => cases done

end JsProof.Test262.RegExpExecSlice
