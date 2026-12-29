import Test262StringRawTagRun

/-! Consume complete assertions. Only side-effect-free string and
number substitutions, literal expectations and literal messages are
accepted. The scanner emits distinct TRV and TV fields. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
namespace JsProof.Test262.StringRawTag
open Objects
open Values (Text)
open TemplateValues (Literal)
open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take textToken)
open TemplateValues.Read (literal atom segment More)

abbrev lexAll := TemplateValues.lex

def finish : Tokens → Option Tokens
  | ⟨.comma,_⟩::⟨.str _,_⟩::t => take [.rp,.semi] t
  | t => take [.rp,.semi] t

def head (t : Tokens) := take
  [.word "assert",.dot,.word "sameValue",.lp,.word "String",.dot,.word "raw"] t

def one (ts : Tokens) : Option (Example × Tokens) := do
  let (l,t) ← literal atom (← head ts)
  let (e,t) ← textToken (← take [.comma] t)
  pure (⟨l,e⟩,← finish t)

def scriptBody : Nat → Tokens → Option Program
  | 0,_ => none
  | _+1,[] => some []
  | n+1,t@(_::_) => do
    let (r,t) ← one t
    return r :: (← scriptBody n t)

def parse (ts : Tokens) : Option Program :=
  if ts.isEmpty then none else scriptBody (ts.length+1) ts

inductive Parsed : Tokens → Program → Prop where
  | endText : Parsed [] []
  | next : one ts = some (r,t) → head ts = some u →
      segment true u = some ((r.literal.first,k),v) →
      More atom k v r.literal.rest t' → Parsed t rs → Parsed ts (r::rs)

theorem complete (ok : scriptBody n ts = some p) : Parsed ts p := by
  induction n generalizing ts p with
  | zero => cases ok
  | succ _ ih =>
    cases ts with
    | nil => cases ok; exact .endText
    | cons x xs =>
      obtain ⟨⟨r,t⟩,first,next⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨rs,tail,eq⟩ := Assign.bind_some_iff.mp next
      cases eq
      obtain ⟨u,enter,rest⟩ := Assign.bind_some_iff.mp first
      obtain ⟨⟨l,t'⟩,tag,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨⟨_,_⟩,_,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨_,_,eq⟩ := Assign.bind_some_iff.mp rest
      cases eq
      obtain ⟨k,v,beginning,more⟩ := TemplateValues.Read.literal_sound tag
      exact .next first enter beginning more (ih tail)

theorem parsed (ok : parse ts = some p) : Parsed ts p := by
  unfold parse at ok
  split at ok
  · cases ok
  · exact complete ok

end JsProof.Test262.StringRawTag
