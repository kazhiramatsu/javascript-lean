import Test262IntlRejectRead
import Test262IntlRejectRun
import ObjectIntlMissing

/-!
Deliberately recognize only the misspelled member. A service named
Segmenter has an independent proof path. Never rewrite either spelling.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlMissing
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := Runtime.Tokens
abbrev Program := List V
def lexAll := IntlReject.lexAll

open PromiseMethod (take)
open IntlReject.Read (bound throws endBody endAssert)

def parse (ts : Tokens) : Option Program := do
  let (vs,name,t) ← bound "optionsArguments" ts
  guard (name = "options")
  let t ← throws "TypeError" t
  let t ← take [.word "new",.word "Intl",.dot,.word "Segment",.lp,
    .lb,.rb,.comma,.word name] t
  let [⟨.rc,_⟩] ← endAssert (← endBody t) | none
  return vs

def verify := IntlReject.nonempty

open Intl.Missing (Absent All failed)
def model : Intl.Missing.Context :=
  ⟨IntlConstruction.global,IntlConstruction.root,11,2⟩
def initial := ((IntlConstruction.initial .segmenter).allocate
    {prototype:=some IntlConstruction.objectProto}).2

theorem missing : Absent model initial := by
  refine ⟨⟨IntlConstruction.global,true,false,true,
    .own (o:={IntlConstruction.plain with properties:=[
      GeneratorMeta.hidden "Intl" (.object IntlConstruction.root) true,
      GeneratorMeta.hidden "Object" (.object IntlConstruction.objectCtor) true,
      GeneratorMeta.hidden "Function" (.object IntlConstruction.functionCtor) true,
      GeneratorMeta.hidden "Symbol" (.object IntlConstruction.symbolCtor) true]}) rfl rfl⟩,
    .parent (o:=IntlConstruction.names .segmenter) rfl rfl rfl ?_⟩
  exact .missing (o:={properties:=[
    GeneratorMeta.hidden "toString" (.object IntlConstruction.toStringId) true]}) rfl rfl rfl

structure Passed (p : Program) : Prop where
  table : IntlReject.CheckedInput p
  exampleRealm : Absent model initial ∧ All model initial p
  conditioned : ∀ (c : Intl.Missing.Context) (h : Store), Absent c h → All c h p

theorem verified {p} (ok : verify p = true) : Passed p :=
  ⟨IntlReject.input ok,⟨missing,failed missing p⟩,fun _ _ m => failed m p⟩
end JsProof.Test262.IntlMissing
