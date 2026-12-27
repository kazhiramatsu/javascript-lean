import Test262AsyncElementsSyntax

/-!
The public async entry cannot be invoked inline as a synchronous method
from the field initializers, private members, or callback assertions. All
calls made by class bodies in this profile are to lexically private names.
Anonymous class expressions and named class declarations share the same
member reader. The original expression terminator is checked by it.
-/
set_option backward.match.sparseCases false
set_option Elab.async false

namespace JsProof.Test262.AsyncElements
open Values Classes Classes.WithProperties

structure Program where
  method : Entry
  others : List Element
  expected : Datum
  assertions : List Step
  deriving Repr, DecidableEq, Lean.ToExpr

def Program.subject (p : Program) : ClassDecl := ⟨"C",none,p.method.member :: p.others⟩

def internal : Action → Bool
  | .publicCall _ | .capture _ => false
  | _ => true

def ordinary (e : Element) : Bool :=
  (e.member.hidden || e.member.name != "m") &&
  match e.member with
  | .generator .. => false
  | .field f => internal f.init
  | .method _ _ b => b.effect.all internal && internal b.result

def classStart (ts : Tokens) : Option (List Classes.Kind × Tokens) := do
  let named : List Classes.Kind := [.word "class",.word "C",.lc]
  if let some rest := takeKinds named ts then return (named,rest)
  let anon : List Classes.Kind := [.word "var",.word "C",.assign,.word "class",.lc]
  return (anon,← takeKinds anon ts)

def privateDecl (ts : Tokens) : Option (Entry × List Element × Tokens) := do
  let (head,ts) ← classStart ts
  let (e,ts) ← entry ts
  let (other,ts) ← declaration none [] (head.map (fun k => ⟨k,false⟩) ++ ts)
  guard (other.members.all ordinary)
  let cls : ClassDecl := ⟨"C",none,e.member :: other.members⟩
  guard cls.checked
  return (e,other.members,ts)

def fieldRef (ts : Tokens) : Option (Reference × Tokens) := do
  let (name,ts) ← word (← takeKinds [.word "c",.dot] ts)
  guard (name != "m")
  return (⟨⟨"c",false⟩,name⟩,ts)

def compareStep (ts : Tokens) : Option (Step × Tokens) := do
  if let some (s,rest) := assertion none ts then
    match s with
    | .same i _ =>
      guard ((i.source == "c" || i.source == "C") && i.receiver.isNone && i.method != "m")
      return (.standard s,rest)
    | .own name proto _ false =>
      guard (name == "C" || (!proto && name == "c"))
      return (.standard s,rest)
    | _ => none
  let ts ← takeKinds [.dot,.word "sameValue",.lp] ts
  let (r,ts) ← fieldRef ts
  let (v,ts) ← literal (← eat .comma ts)
  return (.same r (.literal v),ts)

def assertionList (rev : List Step) : Nat → Tokens → Option (List Step × Tokens)
  | _, ⟨.rc,line⟩ :: rest => do
    guard (!rev.isEmpty)
    return (rev.reverse,⟨.rc,line⟩ :: rest)
  | 0, _ => none
  | n+1, ⟨.word "assert",_⟩ :: ts => do
    let (s,ts) ← compareStep ts
    assertionList (s :: rev) n (← terminate (← assertionEnd ts))
  | n+1, ts => do
    let (r,ts) ← fieldRef ts
    let (v,ts) ← literal (← eat .assign ts)
    assertionList (.write r v :: rev) n (← terminate ts)

def parse (ts : Tokens) : Option Program := do
  let (e,others,ts) ← privateDecl ts
  let (expected,ts) ← callback e (← beforeCall e ts)
  let (steps,ts) ← assertionList [] (ts.length+1) ts
  finish ts
  return ⟨e,others,expected,steps⟩

end JsProof.Test262.AsyncElements
