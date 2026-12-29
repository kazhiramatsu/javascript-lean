import Test262IteratorMethodViewRun

/-! The descriptor key and the property in the direct method access
are read separately. A wrong method is a semantic failure. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorMethodView
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input)
open PrototypeGuards (consume lines)
open PrototypeGlobals (finish)
open IteratorSurface (assertion base claims)

abbrev lexAll := IteratorSurface.lexAll

def decode (ts : Input) : Option Program := do
  let .word name :: .eq :: t ← consume [.word "const"] ts | none
  guard (BoundInvocation.identifier name)
  let t ← consume [.word "Reflect",.dot,.word "getOwnPropertyDescriptor",.lp] t
  let (target,.comma :: .str property :: .rp :: .semi :: t) ← base t | none
  match target with
  | .ctor | .prototype =>
    let (.member e,t) ← base (← assertion t) | none
    let t ← consume [.comma,.word name,.dot,.word "value"] t
    let rest ← claims name 12 (← finish t)
    return ⟨target,property,e,rest⟩
  | _ => none

def parse (ts : Tokens) : Option Program := do
  guard (lines ts)
  decode (ts.map Runtime.Token.lexeme)

theorem no_shadow {ts : Input} {p} (ok : decode ts = some p) :
    ∃ name tail, consume [.word "const"] ts = some (.word name :: .eq :: tail) ∧
      BoundInvocation.identifier name = true := by
  unfold decode at ok
  obtain ⟨_,start,rest⟩ := Objects.Assign.bind_some_iff.mp ok
  split at rest
  · obtain ⟨_,yes,_⟩ := Objects.Assign.bind_some_iff.mp rest
    exact ⟨_,_,start,GeneratorMeta.guarded yes⟩
  · cases rest

end JsProof.Test262.IteratorMethodView
