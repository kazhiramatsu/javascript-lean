import Test262IteratorProxyMapTerms

/-! Bind every reference of the mapper, source and observer and consume
the whole script. Restricted productions retain the line information. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorProxyMap
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input Reader distinct)
open PrototypeGuards (consume lines)
open PrototypeGlobals (finish)

def expectation (log : String) : Reader (Values.Text × Values.Text) := fun ts => do
  let .str sep :: .rp :: .comma :: .str want :: t ← consume [.word "assert",.dot,
    .word "sameValue",.lp,.word log,.dot,.word "join",.lp] ts | none
  return ((sep,want),← finish t)

def input : Reader Source
  | .word "class" :: t => fromClass (.word "class" :: t)
  | t => fromLiteral t

def names (s : Source) (p m : String) := distinct (p::m::s.it::s.factory::s.log::s.names)

def decode (ts : Input) : Option Program := do
  let (s,t) ← input ts
  let (id,t) ← wrapSource s.it s.factory s.log t
  let ((result,raised),t) ← mapped id t
  guard (names s id result)
  let (cmd::tail,t) ← commands result 8 t | none
  let ((sep,goal),[]) ← expectation s.log t | none
  return ⟨s.target,⟨s.input,s.nextError,raised,s.closeText⟩,cmd::tail,sep,goal⟩

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && IteratorInputs.arrows ts)
  decode (ts.map Runtime.Token.lexeme)

theorem parsed {ts : Tokens} {p} (ok : parse ts = some p) :
    lines ts = true ∧ IteratorInputs.arrows ts = true ∧ ∃ s t id u result raised v,
      input (ts.map Runtime.Token.lexeme) = some (s,t) ∧
      wrapSource s.it s.factory s.log t = some (id,u) ∧
      mapped id u = some ((result,raised),v) ∧ names s id result = true := by
  unfold parse at ok
  obtain ⟨_,lex,rest⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨line,arrow⟩ := Bool.and_eq_true_iff.mp (GeneratorMeta.guarded lex)
  unfold decode at rest
  obtain ⟨⟨s,t⟩,first,rest⟩ := Objects.Assign.bind_some_iff.mp rest
  obtain ⟨⟨id,u⟩,second,rest⟩ := Objects.Assign.bind_some_iff.mp rest
  obtain ⟨⟨⟨name,err⟩,v⟩,third,rest⟩ := Objects.Assign.bind_some_iff.mp rest
  obtain ⟨_,test,_⟩ := Objects.Assign.bind_some_iff.mp rest
  exact ⟨line,arrow,s,t,id,u,name,err,v,first,second,third,GeneratorMeta.guarded test⟩

end JsProof.Test262.IteratorProxyMap
