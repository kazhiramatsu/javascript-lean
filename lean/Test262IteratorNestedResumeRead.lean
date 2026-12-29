import Test262IteratorNestedResumeTerms

/-! The final assert.throws argument distinguishes an extracted
function value from an arrow that makes a receiver-preserving call. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorNestedResume
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input Reader distinct)
open PrototypeGuards (consume lines)
open IteratorEager (literal)

abbrev lexAll := IteratorEager.lexAll

def simple (ts : Input) : Option Program := do
  let .word "let" :: .word id :: .semi :: .word "function" :: .word fn :: .lp ::
    .word x :: .rp :: .lc :: .word "let" :: .word tmp :: .eq :: t := ts | none
  guard (distinct [id,fn,x,tmp])
  let t ← consume [.word id,.dot,.word "next",.lp,.rp,.semi,.word "return",
    .word x,.semi,.rc,.word id,.eq] t
  let (xs,t) ← literal t
  let [] ← consume [.dot,.word "map",.lp,.word fn,.rp,.semi,.word "assert",.dot,
    .word "throws",.lp,.word "TypeError",.comma,.word id,.dot,.word "next",.rp,.semi] t | none
  return .extracted xs

def table (ts : Input) : Option Program := do
  let .word "const" :: .word name :: .eq :: .lb :: t := ts | none
  let pairs := match t with | .lb :: _ => true | _ => false
  let (e::es,t) ← entries pairs 5 t | none
  let (row,t) ← IteratorLazy.outer [] name t
  let .word "const" :: .word src :: .eq :: t := t | none
  let (xs,.semi :: .word "const" :: .word fn :: .eq :: t) ← literal t | none
  let t ← consume [.word row] t
  let t ← if pairs then consume [.lb,.number 0,.rb] t else some t
  let .word id :: .semi :: t ← consume [.lp,.word src,.rp,.semi,.word "let"] t | none
  let scope := [id,src,fn,row,name]
  guard (distinct scope)
  if pairs then return .table (e::es) (← handled scope id src fn row xs t)
  let (x,t) ← header id fn src t
  guard (distinct (x::scope))
  let [.rc] ← throws id (← consume [.word id,.dot,.word "next",.lp,.rp,.rp,.semi] t) | none
  return .table (e::es) ⟨xs,none,[.throws]⟩

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && IteratorInputs.arrows ts)
  let xs := ts.map Runtime.Token.lexeme
  if let .word "let" :: _ := xs then simple xs else table xs

theorem restricted {ts p} (ok : parse ts = some p) :
    lines ts = true ∧ IteratorInputs.arrows ts = true := by
  unfold parse at ok
  obtain ⟨_,valid,_⟩ := Objects.Assign.bind_some_iff.mp ok
  exact Bool.and_eq_true_iff.mp (GeneratorMeta.guarded valid)

end JsProof.Test262.IteratorNestedResume
