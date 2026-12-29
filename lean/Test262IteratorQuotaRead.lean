import Test262IteratorQuotaTerms

/-! One dense stream or class, or two stages linked by a mutable
iterator binding. Read the complete body in both Script modes. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorQuota
open BoundInvocation (Input Reader distinct)
open JsProof.Test262.Runtime (Tokens)
open PrototypeGuards (consume lines)

def closed (plan : Plan) (s : Scope) (ts : Input) : Option Job := do
  let ((c::cs,_),[]) ← commands s 16 ts | none
  return ⟨plan,c::cs⟩

def receiver (s : Option Scope) (cls : String) : Reader (String × List String × List String) :=
  fun ts => do
    match s with
    | none =>
      let ((x,_),t) ← declaration ts
      guard (distinct [x,cls])
      return ((x,[x,cls],[]),t)
    | some prev =>
      guard (distinct (cls::prev.used))
      let t ← consume [.word prev.helper,.eq] ts
      return ((prev.helper,cls::prev.used,prev.mutableResults),t)

def custom (s : Option Scope) (ts : Input) : Option Job := do
  let ((cls,src),t) ← classDecl ts
  let ((x,used,mutableResults),t) ← receiver s cls t
  let ((id,_),t) ← declaration (← consume [.word "new",.word cls,.lp,.rp,.semi] t)
  guard (distinct (id::used))
  let (op,t) ← action (← consume [.word x] t)
  closed ⟨src,op⟩ ⟨some x,id,id::used,mutableResults⟩ t

def trailing (s : Scope) (ts : Input) : Option Job := do
  if let .word "class" :: _ := ts then return ← custom (some s) ts
  let (plan,t) ← dense (← consume [.word s.helper,.eq] ts)
  closed plan s t

def decode (ts : Input) : Option Program := do
  if let .word "class" :: _ := ts then return ⟨← custom none ts,none⟩
  let ((x,writable),t) ← declaration ts
  let (plan,t) ← dense t
  let ((c::cs,s),tail) ← commands ⟨none,x,[x],[]⟩ 16 t | none
  if tail.isEmpty then return ⟨⟨plan,c::cs⟩,none⟩
  guard writable
  return ⟨⟨plan,c::cs⟩,some (← trailing s tail)⟩

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && IteratorInputs.arrows ts)
  decode (ts.map Runtime.Token.lexeme)

theorem restricted {ts p} (ok : parse ts = some p) :
    lines ts = true ∧ IteratorInputs.arrows ts = true := by
  unfold parse at ok
  obtain ⟨_,valid,_⟩ := Objects.Assign.bind_some_iff.mp ok
  exact Bool.and_eq_true_iff.mp (GeneratorMeta.guarded valid)

end JsProof.Test262.IteratorQuota
